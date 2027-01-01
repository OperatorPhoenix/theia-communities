"""Hardening regression tests for theia-communities v0.1.1 (B2 exact MVS cliff, bool/NaN refusal, Semantic C14 v3)."""
from __future__ import annotations

import copy
from fractions import Fraction
import unittest

import theia_communities as tc
from theia_communities import ingest as cing
from theia_communities import observatory as cobs
from theia_dynamics.core.schema import TheiaRefusal


class TestTheiaCommunitiesV011Hardening(unittest.TestCase):
    def test_version_is_0_1_1(self) -> None:
        self.assertEqual(tc.__version__, "0.1.6")

    def test_mvs_slack_exact_cliff_and_refusals(self) -> None:
        # 6/11 + 1e-13 MUST NOT snap to 6/11 (v0.1.0 critical defect!)
        above = float(Fraction(6, 11)) + 1e-13
        res = tc.compute_mvs_slack_curve_exact(mult=8, shock_loads=[Fraction(6, 11), above])
        self.assertTrue(res["curve"][0]["feasible"])
        self.assertFalse(res["curve"][1]["feasible"])
        self.assertFalse(res["theorem_applicability"])
        self.assertTrue(res["theorem_fqn"].startswith("TheiaCommunities."))
        self.assertTrue(tc.verify_community_semantic_c14_v3_receipt(res["semantic_c14_v3"]))

        # All-feasible curve yields theorem_applicability=True
        res_ok = tc.compute_mvs_slack_curve_exact(mult=8, shock_loads=[Fraction(0, 11), Fraction(6, 11)])
        self.assertTrue(res_ok["theorem_applicability"])
        self.assertTrue(tc.verify_community_semantic_c14_v3_receipt(res_ok["semantic_c14_v3"]))

        # Reject bool, NaN, Inf
        for bad in ([True], [False], [float("nan")], [float("inf")]):
            with self.assertRaises(TheiaRefusal):
                tc.compute_mvs_slack_curve_exact(mult=8, shock_loads=bad)

    def test_ingest_exact_decimal_and_exact_mean(self) -> None:
        self.assertEqual(cing._parse_magnitude({"magnitude": "0.00001"}), (1, 100000))
        self.assertEqual(cobs._exact_mean([Fraction(1, 1000003)] * 200), Fraction(1, 1000003))

    def test_semantic_c14_v3_on_composition_receipt_and_tamper(self) -> None:
        scan = tc.simulate_and_scan_community_scenario("b1_seasonal_release_surge")
        rec = scan["composition_receipt"]
        self.assertTrue(rec["theorem_fqn"].startswith("TheiaCommunities."))
        self.assertIn("semantic_c14_v3", rec)
        tc.verify_community_receipt_integrity(scan)

        bad = copy.deepcopy(rec["semantic_c14_v3"])
        bad["holds"] = not bad["holds"]
        with self.assertRaises(TheiaRefusal):
            tc.verify_community_semantic_c14_v3_receipt(bad)


if __name__ == "__main__":
    unittest.main()
