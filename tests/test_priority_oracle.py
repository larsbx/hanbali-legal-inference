from collections import Counter
import unittest
from priority_oracle import cases, strict_result
from check_priority import preflight_priority


class OracleControls(unittest.TestCase):
    def test_complete_case_inventory(self):
        rows = list(cases())
        self.assertEqual(Counter(x[0] for x in rows),
                         {"all_graphs":512,"permutations":384,"induced_subsets":512,"adversarial":8})

    def test_independent_existing_dag_preflight(self):
        for group, carrier, edges, rank, expected in cases():
            if group != "all_graphs":
                continue
            try:
                preflight_priority([str(a) for a in carrier], [
                    {"higher": str(h),"lower": str(l),"witness":"synthetic:relation"} for h,l in edges])
                acyclic = True
            except ValueError:
                acyclic = False
            self.assertEqual(acyclic, expected[0] != "cyclic")

    def test_ordered_and_ambiguous_not_rank_selection(self):
        self.assertEqual(strict_result([0,1], [], {0:0,1:3}), ("incomparableMaxima",[0,1]))
        self.assertEqual(strict_result([1,0], [(0,1)], {0:0,1:1}), ("uniqueMaximal",[0]))

    def test_no_missing_transitive_claim_fabricated(self):
        self.assertEqual(strict_result([0,1,2], [(0,1),(1,2)], {0:0,1:1,2:2}), ("malformed",[]))
        self.assertEqual(strict_result([0,1,2], [(0,1),(1,2),(0,2)], {0:0,1:1,2:2}), ("uniqueMaximal",[0]))

    def test_permutation_set_and_unique_identity(self):
        from collections import defaultdict
        outputs=defaultdict(set)
        for group, ids, edges, rank, (status, maxima) in cases():
            if group=="permutations":
                outputs[tuple(edges)].add((status,tuple(sorted(maxima))))
        self.assertEqual(len(outputs),64)
        self.assertTrue(all(len(values)==1 for values in outputs.values()))

if __name__ == "__main__":
    unittest.main()
