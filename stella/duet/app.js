"use strict";
const $=s=>document.getElementById(s);
const D=evidence, refs=D.lua_table, items=D.artifacts, ids=Object.keys(items), keys=Object.keys(D.selected);
const codes=[0,1,2], cmds=[0,1], label=["off","on","reset"], maps={}, inverse={};
const state=p=>(p>>1)&3, effect=p=>p&8?(p>>4)&1:null;
const check=(x,msg)=>{if(!x)throw Error(msg)};
const text=(id,value)=>{$(id).textContent=value};
const display=x=>x.toLocaleString("en-US");
const at=(k,p,x)=>items[k].table[2*p+x];
const lua=(s,x)=>refs[s*2+x];
const mapEqual=(x,y)=>x.length===y.length&&x.every((v,i)=>v===y[i]);
const reduced=matchMedia("(prefers-reduced-motion: reduce)");
let args=["A","B",1,1], converted=false;
function infer(t) {
  const count=[0,0,0], exact=[];
  for(const a of codes)for(const b of codes)for(const c of codes) {
    const m=[a,b,c];
    let ret=true,next=true,events=true;
    for(const s of codes)for(const x of cmds) {
      const expected=lua(s,x), actual=t[2*m[s]+x];
      ret&&=(actual&1)===(expected&1);
      next&&=state(actual)===m[state(expected)];
      events&&=effect(actual)===effect(expected);
    }
    if(!ret)continue; count[0]++;
    if(!next)continue; count[1]++;
    if(!events)continue; count[2]++; exact.push(m);
  }
  return {count,exact};
}
function receipt(){
  for(const k of ids) {
    const item=items[k], result=infer(item.table), c=result.count, j=item.inference;
    check(mapEqual(c,[j.returns,j.next_state,j.full]),"inference disagreement");
    check(D.modes.every(m=>item.receipts[m].accepted&&item.receipts[m].seals===15),"admission disagreement");
    if(c[2]===1){
      maps[k]=result.exact[0];
      check(mapEqual(maps[k],D.selected[k]),"different mapping");
      inverse[k]=codes.map(i=>maps[k].indexOf(i));
    }
    const row=document.createElement("tr");
    row.innerHTML='<th scope="row"><button aria-label="Try build '+k+'">'+k+'</button></th><td>'+item.bytes+
      '</td><td class="yes">✓</td>'+c.map(n=>'<td>'+n+'</td>').join("");
    row.querySelector("button").onclick=()=>choose([k==="A"?"B":"A",k,1,1]);
    $("gateRows").append(row);
    if(k in maps)$("first").add(new Option(k,k));
    $("second").add(new Option(k,k));
  }
  check(mapEqual(Object.keys(maps),keys),"selection disagreement");
}
function trace([a,b,x,y]){
  const p=at(a,maps[a][2],x), s=state(p), logical=inverse[a][s];
  const ref1=lua(2,x),ref2=lua(state(ref1),y);
  const incoming=maps[b]?.[logical], raw=at(b,s,y);
  const fixed=incoming===undefined?null:at(b,incoming,y);
  check((p&25)===(ref1&25)&&state(ref1)===logical,"first call disagrees");
  if(fixed!==null)check((fixed&25)===(ref2&25)&&inverse[b][state(fixed)]===state(ref2),"second call disagrees");
  return {p,s,logical,ref1,ref2,raw,fixed,incoming};
}
function choose(next){
  args=next;
  render();
  $("top").scrollIntoView({block:"start"});
  kiss();
}
function render(){
  const [a,b,x,y]=args;
  $("first").value=a;$("second").value=b;
  for(const [i,n] of [["cmd1",x],["cmd2",y]])for(const button of $(i).children)
    button.setAttribute("aria-pressed",String(+button.dataset.x===n));
  const {p,s,logical,ref1,ref2,raw,fixed,incoming}=trace(args), ok=fixed!==null;
  const bad=effect(raw)!==effect(ref2), repeated=x===y;
  const verdict=ok?"Mapping found":"No mapping";
  text("verdict",verdict);$("verdict").classList.toggle("bad",!ok);
  text("story",!ok?"Stella admitted X. Sol rejects it.":!bad?"The writes agree here.":repeated?"The raw copy writes twice.":"The raw copy misses a write.");
  const problem=!ok?"X always writes. No assignment of its three storage codes can suppress a duplicate.":
    a+" stores “"+label[logical]+"” as "+s+". "+b+" reads "+s+" as “"+label[inverse[b][s]]+".” "+
    (incoming===s?"This command needs no conversion.":"Sol passes "+incoming+" so "+b+" reads “"+label[logical]+".”");
  text("status",problem);
  text("aCode",s);text("bCode",ok?incoming:"?");
  text("aLabel",a+" · "+label[logical].toUpperCase());text("bLabel",ok?b+" · "+label[logical].toUpperCase():"X · UNMATCHED");
  const cell=(value,expected)=>{
    if(value===null)return '<td class="none">Excluded</td>';
    const w=effect(value);
    if(w!==effect(expected))return '<td class="fault">'+(w===null?"Missed write":"Extra write")+'</td>';
    return w===null?"<td>No write</td>":'<td class="event">Write '+label[w]+'</td>';
  };
  $("traces").innerHTML=[["Lua",ref1,ref2],["Raw copy",p,raw],["Converted",p,fixed]].map(
    ([title,left,right])=>'<tr><th scope="row">'+title+'</th>'+cell(left,ref1)+cell(right,ref2)+'</tr>').join("");
  $("kiss").disabled=!ok;
  $("kiss").innerHTML=ok?'Replay the kiss <span aria-hidden="true">♡</span>':"No compatible handoff";
  $("cosmos").setAttribute("aria-label",problem);
}
function grid(){
  text("fixed",converted?"Show raw counts":"Show converted counts");
  $("fixed").setAttribute("aria-pressed",String(converted));
  text("gridTitle",converted?"Converted handoff errors":"Raw handoff errors");
  $("matrix").replaceChildren();
  const head=n=>{const el=document.createElement("span");el.className="coord";el.textContent=n;$("matrix").append(el)};
  head("↘");keys.forEach(head);
  for(const a of keys){
    head(a);
    for(const b of keys) {
      const r=D.edges.find(e=>e.old===a&&e.new===b);
      let extra=0,missed=0,witness=null;
      for(const x of [1,0])for(const y of [1,0]){
        const test=[a,b,x,y],z=trace(test);
        if(effect(z.raw)!==effect(z.ref2)){
          if(effect(z.raw)===null)missed++;else extra++;
          if(witness===null)witness=test;
        }
      }
      check(r.extra===extra&&r.missing===missed,"measured cell differs");
      const button=document.createElement("button"),count=converted?0:extra+missed;
      button.textContent=count;button.className="n"+count;
      button.setAttribute("aria-label",a+" to "+b+", "+count+" errors out of four. Load example");
      button.onclick=()=>choose(witness||[a,b,1,1]);
      $("matrix").append(button);
    }
  }
}
let animation;
function pose(seconds) {
  const crop=x=>Math.min(1,Math.max(0,x)), ease=x=>(1-Math.cos(Math.PI*crop(x)))/2;
  const f=ease(seconds/.85)-ease((seconds-1.24)/.99), arc=Math.sin(f*Math.PI);
  $("sun").setAttribute("transform","translate("+(101*f)+" "+(-15*arc)+")");
  $("star").setAttribute("transform","translate("+(-72*f)+" "+(15*arc)+")");
  const t=crop((seconds-.77)/1.07);
  $("heart").setAttribute("opacity",String(ease(t/.18)*(1-ease((t-.55)/.45))));
  $("heart").setAttribute("transform","translate(320,"+(129-79*t)+") scale("+(0.35+ease(t/.18)*.9)+")");
}
function kiss(){
  if(animation)cancelAnimationFrame(animation);
  pose(0);
  if(reduced.matches||$("kiss").disabled)return;
  const start=performance.now();
  function tick(now){const t=(now-start)/1000;pose(t);if(t<2.24)animation=requestAnimationFrame(tick)}
  animation=requestAnimationFrame(tick);
}
function heavens(){
  let seed=8735;
  function rng(){seed=(1664525*seed+1013904223)>>>0;return seed/4294967296}
  for(let n=0;n<73;n++){
    const c=document.createElementNS("http://www.w3.org/2000/svg","circle");
    for(const [key,val] of Object.entries({cx:5+rng()*630,cy:5+rng()*228,r:.38+1.1*rng(),opacity:.22+.55*rng(),fill:"#eee6ff"}))
      c.setAttribute(key,val);
    $("stars").append(c);
  }
}
function replay(){
  const button=$("replay"), rows=keys.map(k=>items[k].table), enc=keys.map(k=>maps[k]), dec=keys.map(k=>inverse[k]);
  let len=1, rank=0, calls=0, cases=0, writes=0, switches=0;
  const syms=new Uint8Array(6), want=D.replay.per_mode, alphabet=keys.length*2;
  button.disabled=true;
  function batch(){
    try{
      const history=D.histories[len-1], limit=alphabet**len, end=Math.min(rank+76000,limit);
      for(;rank<end;rank++){
        let q=rank, word=0, logical=2, prior=-1;
        for(let j=len-1;j>=0;j--){syms[j]=q%alphabet;word|=(syms[j]&1)<<(len-1-j);q=(q/alphabet)|0}
        for(let j=0;j<len;j++){
          const v=syms[j]>>1,x=syms[j]&1;
          const now=rows[v][2*enc[v][logical]+x];
          logical=dec[v][state(now)];
          if(((now&25)|(logical<<1))!==history[word*len+j])throw Error("Mismatch in history "+(cases+1)+", call "+(j+1));
          calls++;writes+=(now>>3)&1;if(j&&prior!==v)switches++;prior=v;
        }
        cases++;
      }
      text("progress",display(cases)+" of "+display(want.traces)+" histories replayed");
      if(rank===limit){len++;rank=0}
      if(len<=D.histories.length){requestAnimationFrame(batch);return}
      check(calls===want.calls&&cases===want.traces&&writes===want.writes&&switches===want.switches,"Incomplete replay");
      text("replay","✓ "+display(calls)+" calls matched");
      text("progress",display(switches)+" changes of build. "+display(writes)+" writes. No differences from Lua.");
      button.disabled=false;button.dataset.result="ok";
    }catch(error){text("replay","Replay stopped");text("progress",error.message);button.dataset.result="failed";button.disabled=false}
  }
  delete button.dataset.result;text("replay","Checking…");requestAnimationFrame(batch);
}
receipt();heavens();grid();render();
$("first").onchange=e=>{args[0]=e.target.value;render();kiss()};
$("second").onchange=e=>{args[1]=e.target.value;render();kiss()};
for(const [id,index] of [["cmd1",2],["cmd2",3]])for(const b of $(id).children)
  b.onclick=()=>{args[index]=+b.dataset.x;render();kiss()};
$("reset").onclick=()=>{args=["A","B",1,1];render();kiss()};
$("control").onclick=()=>choose(["A","X",1,1]);
$("fixed").onclick=()=>{converted=!converted;grid()};
$("replay").onclick=replay;
$("kiss").onclick=kiss;
document.fonts.ready.then(kiss);
