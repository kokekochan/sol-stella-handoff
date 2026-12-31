"""Optional offline UI checks. Install Playwright and Chromium separately."""

import itertools
import json
import os
from pathlib import Path
import shutil
import unittest

from playwright.sync_api import sync_playwright


OUT = Path(__file__).resolve().parent / "results"
PAGE = (OUT / "sol-stella.html").read_text()
REPORT = json.loads((OUT / "observations.json").read_text())
NAMES = "ABCDEF"


class ReplayPage(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        engine = sync_playwright().start()
        cls.addClassCleanup(engine.stop)
        cls.browser = engine.chromium.launch(
            executable_path=os.getenv("CHROMIUM") or shutil.which("chromium"))
        cls.addClassCleanup(cls.browser.close)

    def setUp(self):
        context = self.browser.new_context(offline=True, reduced_motion="reduce")
        self.addCleanup(context.close)
        self.page = p = context.new_page()
        self.errors = []
        p.set_default_timeout(6500)
        p.on("pageerror", lambda e: self.errors.append(str(e)))
        p.on("request", lambda r: self.errors.append("external request " + r.url[:70]))
        p.on("console", lambda m: self.errors.append(m.text) if m.type == "error" else None)
        p.set_content(PAGE)
        p.evaluate("document.fonts.ready")

    def tearDown(self):
        self.assertFalse(self.errors)

    def test_native_matrix(self):
        p = self.page
        matrix = p.locator("#matrix button")
        counts = list(map(int, matrix.all_inner_texts()))
        self.assertEqual(len(counts), 36)
        self.assertEqual(counts, [r["extra"]+r["missing"] for r in REPORT["edges"]])
        self.assertEqual(sum(counts), 72)
        for i, count in enumerate(counts):
            matrix.nth(i).click()
            self.assertEqual(p.locator("#first").input_value(), NAMES[i//6])
            self.assertEqual(p.locator("#second").input_value(), NAMES[i%6])
            self.assertEqual(p.locator("#traces .fault").count(), int(count != 0))
        p.locator("#fixed").click()
        self.assertEqual(matrix.all_inner_texts(), ["0"]*36)
        p.locator("#fixed").click()
        self.assertEqual(list(map(int, matrix.all_inner_texts())), counts)

    def test_every_example(self):
        p = self.page
        layouts = REPORT["selected"]
        for a, b in itertools.product(NAMES, repeat=2):
            p.locator("#first").select_option(a)
            p.locator("#second").select_option(b)
            for x, y in itertools.product((0, 1), repeat=2):
                p.locator("#cmd1 button").nth(x).click()
                p.locator("#cmd2 button").nth(y).click()
                self.assertEqual(p.locator("#aCode").text_content(), str(layouts[a][x]))
                self.assertEqual(p.locator("#bCode").text_content(), str(layouts[b][x]))
                rows = p.locator("#traces tr").all_inner_texts()
                self.assertEqual(rows[0].split("\t")[1:], rows[2].split("\t")[1:])
                raw_writes = layouts[a][x] != layouts[b][y]
                self.assertEqual(p.locator("#traces .fault").count(), int(raw_writes != (x != y)))

    def test_control_and_replay(self):
        p = self.page
        p.locator("#control").click()
        self.assertEqual(p.locator("#second").input_value(), "X")
        self.assertTrue(p.locator("#kiss").is_disabled())
        self.assertEqual(p.locator("#traces .none").inner_text(), "Excluded")
        p.locator("#reset").click()
        self.assertTrue(p.locator("#kiss").is_enabled())
        p.locator("#replay").click()
        self.assertIn("19,248,492", p.locator('#replay[data-result="ok"]').inner_text())
        self.assertIn("13,325,880", p.locator("#progress").inner_text())

    def test_changed_lua_event(self):
        self.page.evaluate("evidence.histories[1][1] ^= 8")
        self.page.locator("#replay").click()
        self.page.wait_for_selector('#replay[data-result="failed"]')
        self.assertEqual(self.page.locator("#progress").inner_text(), "Mismatch in history 13, call 2")

    def test_sizes_and_kiss(self):
        p = self.page
        for w in (320, 390, 550, 768, 921, 1024, 1360, 1600):
            p.set_viewport_size(dict(width=w, height=860))
            p.locator("#kiss").click()
            self.assertEqual(p.locator("#heart").get_attribute("opacity"), "0")
            for node in p.locator("summary").all():
                node.click()
                self.assertTrue(p.evaluate("document.documentElement.scrollWidth <= innerWidth"))
                node.click()
        p.emulate_media(reduced_motion="no-preference")
        p.locator("#kiss").click()
        p.wait_for_function("Number(document.querySelector('#heart').getAttribute('opacity')) > 0.9")
        p.wait_for_function("Number(document.querySelector('#heart').getAttribute('opacity')) === 0")


if __name__ == "__main__":
    unittest.main(verbosity=2)
