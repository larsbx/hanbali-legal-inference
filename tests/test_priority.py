import unittest
from check_priority import preflight_priority

def e(h, l, w="synthetic:control"):
    return {"higher": h, "lower": l, "witness": w}

class PriorityControls(unittest.TestCase):
    def test_independent_graphs_no_selection(self):
        self.assertIsNone(preflight_priority(["a","b"], []))
        self.assertIsNone(preflight_priority(["a","b","c"], [e("a","b"),e("c","b")]))

    def test_empty_carrier(self):
        self.assertIsNone(preflight_priority([], []))
        with self.assertRaises(ValueError):
            preflight_priority([], [e("a","b")])

    def test_cycles_including_disconnected(self):
        for edges in ([e("a","b"),e("b","a")], [e("a","a")],
                      [e("b","c"),e("c","d"),e("d","b")]):
            with self.assertRaises(ValueError):
                preflight_priority(["a","b","c","d"], edges)

    def test_duplicate_id_and_edge(self):
        with self.assertRaises(ValueError):
            preflight_priority(["a","a"], [])
        with self.assertRaises(ValueError):
            preflight_priority(["a","b"], [e("a","b"),e("a","b","synthetic:other")])

    def test_missing_witness_and_unknown_id(self):
        for edge in (e("a","b"," "), e("a","ghost")):
            with self.assertRaises(ValueError):
                preflight_priority(["a","b"], [edge])

    def test_structural_preflight_does_not_attest_witness(self):
        self.assertIsNone(preflight_priority(["a","b"], [e("a","b","synthetic:not-verified")]))
