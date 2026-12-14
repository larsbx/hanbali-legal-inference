import unittest
from audit_priority import audit, EXPECTED, MARKERS


class AuditControls(unittest.TestCase):
    def test_exact_and_negative_receipts(self):
        lines=[f"'{n}' depends on axioms: [propext, Quot.sound]" for n in sorted(EXPECTED)]
        good="\n".join(lines+list(MARKERS))
        audit(good)
        for bad in ("\n".join(lines[1:]+list(MARKERS)),good+"\n"+lines[0],
                    good.replace("Quot.sound","Classical.choice"), good.replace(MARKERS[0],""),
                    good+"\n'Forged' does not depend on any axioms",
                    good.replace("propext","sorryAx")):
            with self.assertRaises(ValueError):
                audit(bad)
if __name__=="__main__":
    unittest.main()
