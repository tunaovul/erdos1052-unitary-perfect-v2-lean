import Erdos1052UnitaryPerfect

/-! Checks that `Erdos1052UnitaryPerfect.proof` proves `Erdos1052UnitaryPerfect.statement` and
prints the axioms the proof depends on. -/

theorem check : Erdos1052UnitaryPerfect.statement := Erdos1052UnitaryPerfect.proof

#print axioms check
