import Std

/- Sol × Stella. Values below are measured inputs. This file reasons about those
   transition tables. It does not formalize the native verifier or the CPU. -/
namespace Handoff

set_option maxHeartbeats 3000000
abbrev Cell := Fin 3
abbrev Version := Fin 6
abbrev Obs := Bool × List Bool
abbrev Step := Obs × Cell
abbrev Call := Version × Bool

-- Rows are ordered by code 0,1,2 then command off/on. Row 7 is the control.
def refRow : List Nat := [0, 27, 8, 3, 8, 27]
def rows : List (List Nat) := [[0, 27, 8, 3, 8, 27], [10, 1, 2, 25, 10, 25], [0, 29, 8, 29, 8, 5], [12, 1, 12, 25, 4, 25], [10, 29, 2, 29, 10, 5], [12, 27, 12, 3, 4, 27], [8, 27, 8, 27, 8, 27]]
def maps : List (List Nat) := [[0, 1, 2], [1, 0, 2], [0, 2, 1], [2, 0, 1], [1, 2, 0], [2, 1, 0]]
def sizes : List Nat := [51, 54, 51, 54, 54, 54, 22]

def unpack (n : Nat) : Step :=
  ((n.testBit 0, if n.testBit 3 then [n.testBit 4] else []), Fin.ofNat' 3 ((n / 2) % 4))

-- Reject noncanonical state codes, an event value without an event, or excess bits.
def pack (z : Step) : Nat :=
  z.1.1.toNat + 2*z.2.val +
  match z.1.2 with
  | [] => 0
  | [x] => 8 + 16*x.toNat
  | _ => 255

theorem canonical :
    rows.length = 7 ∧ maps.length = 6 ∧ sizes.length = 7 ∧
    (refRow :: rows).all (fun r => r.length == 6 &&
        r.all (fun n => pack (unpack n) == n)) = true ∧
    maps.all (fun m => m.length == 3 && m.all (fun s => s < 3)) = true := by decide

def lookup (row : List Nat) (s : Cell) (x : Bool) : Step :=
  unpack (row.getD (2 * s.val + x.toNat) 255)

def refStep := lookup refRow
def step (v : Version) := lookup (rows.getD v.val [])
def control := lookup (rows.getD 6 [])
def encode (v : Version) (s : Cell) : Cell :=
  Fin.ofNat' 3 ((maps.getD v.val []).getD s.val 255)
def decode (v : Version) (p : Cell) : Cell :=
  if encode v 0 = p then 0 else if encode v 1 = p then 1 else 2

def mapNext (f : Cell → Cell) (z : Step) : Step := (z.1, f z.2)
def target (x : Bool) : Cell := if x then 1 else 0

-- Reference behavior includes return, the optional channel-0 write, and next state.
theorem lua : ∀ (s : Cell) (x : Bool),
    refStep s x = ((x, if s = target x then [] else [x]), target x) := by decide

theorem inverse : ∀ (v : Version) (s : Cell),
    decode v (encode v s) = s ∧ encode v (decode v s) = s := by decide

theorem refinement : ∀ (v : Version) (s : Cell) (x : Bool),
    step v (encode v s) x = mapNext (encode v) (refStep s x) := by decide

-- Off and on as separate probes distinguish all three logical states.
theorem distinguish : ∀ s t : Cell,
    (refStep s false).1 = (refStep t false).1 →
    (refStep s true).1 = (refStep t true).1 → s = t := by decide

theorem observed (v : Version) (p : Cell) (x : Bool) :
    (step v p x).1 = (refStep (decode v p) x).1 := by
  have h := congrArg Prod.fst (refinement v (decode v p) x)
  rw [(inverse v p).2] at h
  exact h

theorem unique_encoding (v : Version) (f : Cell → Cell)
    (h : ∀ s x, (step v (f s) x).1 = (refStep s x).1) : f = encode v := by
  funext s
  have d : decode v (f s) = s :=
    distinguish _ _ ((observed v _ false).symm.trans (h s false))
                     ((observed v _ true).symm.trans (h s true))
  exact (inverse v (f s)).2.symm.trans (congrArg (encode v) d)

-- A handoff is derived from local encodings. It is forced even by observable outputs alone.
def transfer (a b : Version) (p : Cell) : Cell := encode b (decode a p)

theorem unique_transfer (a b : Version) (f : Cell → Cell) :
    (∀ p x, (step b (f p) x).1 = (step a p x).1) ↔ f = transfer a b := by
  constructor
  · intro h
    funext p
    have e (x : Bool) : (refStep (decode b (f p)) x).1 = (refStep (decode a p) x).1 := by
      rw [← observed, ← observed, h p x]
    exact (inverse b (f p)).2.symm.trans
      (congrArg (encode b) (distinguish _ _ (e false) (e true)))
  · intro h p x
    rw [h, transfer, refinement, observed a]
    rfl

theorem compose (a b c : Version) (p : Cell) :
    transfer b c (transfer a b p) = transfer a c p := by
  unfold transfer
  rw [(inverse b _).1]

def play (old : Version) (p : Cell) : List Call → List Obs × Cell
  | [] => ([], decode old p)
  | (v,x) :: rest =>
    let now := step v (transfer old v p) x
    let later := play v now.2 rest
    (now.1 :: later.1, later.2)

def luaPlay (s : Cell) : List Bool → List Obs × Cell
  | [] => ([], s)
  | x :: rest =>
    let now := refStep s x
    let later := luaPlay now.2 rest
    (now.1 :: later.1, later.2)

theorem any_trace (calls : List Call) (old : Version) (p : Cell) :
    play old p calls = luaPlay (decode old p) (calls.map Prod.snd) := by
  induction calls generalizing old p with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨v,x⟩ := c
    simp only [play, transfer, refinement, mapNext, ih, List.map_cons, luaPlay, (inverse v _).1]

-- Every distinct directed pair has a two-command witness against raw reuse from reset.
theorem raw_boundary : ∀ a b : Version,
    (∀ x y : Bool, (step b (step a (encode a 2) x).2 y).1 =
      (refStep (refStep 2 x).2 y).1) ↔ a = b := by decide

-- The smallest admitted artifact preserves the return and logical next state under identity.
theorem smallest : ∀ v : Version, sizes.getD 6 255 < sizes.getD v.val 0 := by decide
theorem control_value_state : ∀ (s : Cell) (x : Bool),
    (control s x).1.1 = (refStep s x).1.1 ∧ (control s x).2 = (refStep s x).2 := by decide

-- One call from reset cannot separate the control from the specification.
-- Two calls suffice exactly when the command is repeated.
theorem control_reset : ∀ x : Bool, control 2 x = refStep 2 x := by decide
theorem control_two_calls : ∀ x y : Bool,
    (control (control 2 x).2 y ≠ refStep (refStep 2 x).2 y) ↔ x = y := by decide

-- No state relabelling can make its repeated-command write disappear.
theorem no_encoding (f : Cell → Cell) :
    ¬ (∀ s x, (control (f s) x).1 = (refStep s x).1) := by
  intro h
  have wrong : ∀ p : Cell, (control p false).1 ≠ (refStep 0 false).1 := by decide
  exact wrong (f 0) (h 0 false)

#print axioms any_trace
#print axioms unique_transfer
#print axioms raw_boundary
#print axioms no_encoding
end Handoff
