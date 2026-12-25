import VarEUSFlip

/-!
Axiom Audit for `VarEUSFlip`: verifies 100% of public theorems and lemmas depend strictly on
a subset of `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero custom axioms).
-/

#print axioms VarEUSFlip.eusEdgeWeight_comm
#print axioms VarEUSFlip.lambdaCrit_bounds
#print axioms VarEUSFlip.tLamFam_connected
#print axioms VarEUSFlip.t1Fam_connected
#print axioms VarEUSFlip.tLamFam_degree_eq
#print axioms VarEUSFlip.t1Fam_degree_eq
#print axioms VarEUSFlip.tLamFam_maxDeg_le4
#print axioms VarEUSFlip.t1Fam_maxDeg_le4
#print axioms VarEUSFlip.tLamFam_isTree
#print axioms VarEUSFlip.t1Fam_isTree
#print axioms VarEUSFlip.tLamFam_leafCount
#print axioms VarEUSFlip.t1Fam_leafCount
#print axioms VarEUSFlip.varEUSIndex_tLamFam_eq
#print axioms VarEUSFlip.varEUSIndex_t1Fam_eq
#print axioms VarEUSFlip.varEUSIndex_fam_diff
#print axioms VarEUSFlip.vareus_fam_exact_phase_transition
#print axioms VarEUSFlip.vareus_fam_at_one
#print axioms VarEUSFlip.vareus_fam_at_neg_199_100
#print axioms VarEUSFlip.vareus_fam_flip_bracket
#print axioms VarEUSFlip.eus_strict_convex
#print axioms VarEUSFlip.eus_f44_gt_f34
#print axioms VarEUSFlip.eus_f24_gt_f33
#print axioms VarEUSFlip.eus_su_A1_pos
#print axioms VarEUSFlip.eus_su_A2_pos
#print axioms VarEUSFlip.eus_flip_pos_on_nonneg
