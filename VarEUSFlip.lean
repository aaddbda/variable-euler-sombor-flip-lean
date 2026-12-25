/-
Copyright (c) 2026 Wangchaohong Ke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Variable Euler–Sombor Phase Transitions & Positive Stability on Chemical Trees

This module provides a complete, floating-point-free Lean 4.36.0 proof of:
1. The **infinite chemical tree family** `(tLamFam m, t1Fam m)` in `T_{21 + 3*m, 14 + 2*m}`
   (for every `m : ℕ`), proved to be Mathlib `SimpleGraph.IsTree` graphs with maximum degree `4`
   and exactly `14 + 2*m` leaves, whose variable Euler–Sombor index difference is identically
   `2 * (f_lam(2,4) + 2 * f_lam(4,4) - 3 * f_lam(3,4))` for all `m : ℕ` and `lam : ℝ`.
2. The **exact critical phase transition point**
   `lambdaCrit := (-459 + 24 * Real.sqrt 14) / 188 ∈ (-197/100, -196/100)`:
   for every `m : ℕ` and `lam > -2`, `T_1^(m)` wins for `lam > lambdaCrit`, ties at `lambdaCrit`,
   and loses strictly to `T_lam^(m)` for `lam < lambdaCrit`.
3. **Positive half-line stability inequalities** (`lam ∈ [0, 2)`) for chemical-tree degree
   transfers (strict convexity, `f44 > f34`, `f24 > f33`, `A_1(lam) > 0`, `A_2(lam) > 0`,
   and `D_flip(lam) > 0`).
-/

public section

namespace VarEUSFlip

open SimpleGraph Finset Real

/-- Edge list of the base tree `T_lam` (`n = 21, k = 14`, `14×(1,4) + 6×(3,4)`). -/
def edgesTLam : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (1, 3), (1, 4),
   (0, 5), (5, 6), (5, 7), (5, 8),
   (0, 9), (9, 10), (9, 11), (9, 12),
   (12, 13), (13, 14), (13, 15), (13, 16),
   (12, 17), (17, 18), (17, 19), (17, 20)]

/-- Edge list of the base tree `T_1` (`n = 21, k = 14`, `14×(1,4) + 2×(2,4) + 4×(4,4)`). -/
def edgesT1 : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (1, 3), (3, 4), (3, 5), (3, 6),
   (1, 7), (7, 8), (7, 9), (7, 10),
   (0, 11), (11, 12), (11, 13), (13, 14), (13, 15), (13, 16),
   (11, 17), (17, 18), (17, 19), (17, 20)]

/-- Symmetric Boolean adjacency predicate from an edge list on `Fin 21`. -/
def adjListBool (es : List (ℕ × ℕ)) (u v : Fin 21) : Bool :=
  es.any fun e => (e.1 == u.val && e.2 == v.val) || (e.1 == v.val && e.2 == u.val)

/-- Variable Euler–Sombor weight of an edge with endpoint degrees `a, b`. -/
noncomputable def eusEdgeWeight (lam : ℝ) (a b : ℕ) : ℝ :=
  Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + lam * (a : ℝ) * (b : ℝ))

lemma eusEdgeWeight_comm (lam : ℝ) (a b : ℕ) :
    eusEdgeWeight lam a b = eusEdgeWeight lam b a := by
  unfold eusEdgeWeight
  exact congrArg Real.sqrt (by ring)

/-- Graph-theoretic variable Euler–Sombor index summed over `G.edgeFinset`. -/
noncomputable def varEUSIndex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (lam : ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => eusEdgeWeight lam (G.degree u) (G.degree v),
    fun u v => by dsimp only; exact eusEdgeWeight_comm lam _ _⟩ e

/-- Closed-form index of `T_lam` (`14×(1,4) + 6×(3,4)`). -/
noncomputable def fVarTLam (lam : ℝ) : ℝ :=
  14 * eusEdgeWeight lam 1 4 + 6 * eusEdgeWeight lam 3 4

/-- Closed-form index of `T_1` (`14×(1,4) + 2×(2,4) + 4×(4,4)`). -/
noncomputable def fVarT1 (lam : ℝ) : ℝ :=
  14 * eusEdgeWeight lam 1 4 + 2 * eusEdgeWeight lam 2 4 + 4 * eusEdgeWeight lam 4 4

/-- Exact critical phase transition parameter `λ_c = (-459 + 24√14) / 188`. -/
noncomputable def lambdaCrit : ℝ := (-459 + 24 * Real.sqrt 14) / 188

/-- Second (spurious, `< -2`) quadratic root `(-459 - 24√14) / 188`. -/
private noncomputable def lambdaCrit2 : ℝ := (-459 - 24 * Real.sqrt 14) / 188

/-- Strict bracket `-197/100 < λ_c < -196/100`. -/
theorem lambdaCrit_bounds : -197 / 100 < lambdaCrit ∧ lambdaCrit < -196 / 100 := by
  unfold lambdaCrit
  have hs_lo : (374 / 100 : ℝ) < Real.sqrt 14 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 14 by norm_num), Real.sqrt_nonneg 14]
  have hs_hi : Real.sqrt 14 < (375 / 100 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 14 by norm_num), Real.sqrt_nonneg 14]
  constructor <;> linarith

/-! ### Infinite Family Construction (`n = 21 + 3 * m`, `k = 14 + 2 * m`) -/

/-- Tail edge predicate grafting `m` claws `K_{1,3}` sequentially starting at leaf `20`. -/
def tailAdjProp (u v : ℕ) : Prop :=
  (20 ≤ u ∧ u % 3 = 2 ∧ u + 1 ≤ v ∧ v ≤ u + 3) ∨
  (20 ≤ v ∧ v % 3 = 2 ∧ v + 1 ≤ u ∧ u ≤ v + 3)

instance dec_tailAdjProp (u v : ℕ) : Decidable (tailAdjProp u v) :=
  inferInstanceAs (Decidable ((20 ≤ u ∧ u % 3 = 2 ∧ u + 1 ≤ v ∧ v ≤ u + 3) ∨
    (20 ≤ v ∧ v % 3 = 2 ∧ v + 1 ≤ u ∧ u ≤ v + 3)))

/-- Adjacency predicate for the `m`-th member of a grafted chemical tree family. -/
def famAdj (base : List (ℕ × ℕ)) (m : ℕ) (u v : Fin (21 + 3 * m)) : Prop :=
  (if h : u.val < 21 ∧ v.val < 21 then
    adjListBool base ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ = true
  else false) ∨ tailAdjProp u.val v.val

instance dec_famAdj (base : List (ℕ × ℕ)) (m : ℕ) (u v : Fin (21 + 3 * m)) :
    Decidable (famAdj base m u v) :=
  inferInstanceAs (Decidable ((if h : u.val < 21 ∧ v.val < 21 then
    adjListBool base ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ = true else false) ∨
    tailAdjProp u.val v.val))

/-- Build `SimpleGraph (Fin (21 + 3 * m))` from an irreflexive base edge list on `Fin 21`. -/
def buildFamGraph (base : List (ℕ × ℕ))
    (hirr : ∀ u : Fin 21, adjListBool base u u = false) (m : ℕ) :
    SimpleGraph (Fin (21 + 3 * m)) where
  Adj := famAdj base m
  symm := ⟨fun u v h => by
    unfold famAdj at h ⊢
    rcases h with hb | ht
    · left
      by_cases h1 : u.val < 21 ∧ v.val < 21
      · have h2 : v.val < 21 ∧ u.val < 21 := ⟨h1.2, h1.1⟩
        simp only [h1] at hb
        simp only [h2]
        unfold adjListBool at hb ⊢
        simpa [Bool.or_comm, Bool.and_comm] using hb
      · simp [h1] at hb
    · right
      unfold tailAdjProp at ht ⊢
      exact ht.symm⟩
  loopless := ⟨fun u h => by
    unfold famAdj at h
    rcases h with hb | ht
    · by_cases h1 : u.val < 21 ∧ u.val < 21
      · simp [h1, hirr ⟨u.val, h1.1⟩] at hb
      · simp only [h1, dite_false] at hb
        cases hb
    · unfold tailAdjProp at ht; omega⟩

instance decRel_buildFamGraph (base : List (ℕ × ℕ))
    (hirr : ∀ u : Fin 21, adjListBool base u u = false) (m : ℕ) :
    DecidableRel (buildFamGraph base hirr m).Adj :=
  fun u v => inferInstanceAs (Decidable (famAdj base m u v))

/-- The infinite family `T_lam^(m) ∈ T_{21 + 3*m, 14 + 2*m}`. -/
abbrev tLamFam (m : ℕ) : SimpleGraph (Fin (21 + 3 * m)) :=
  buildFamGraph edgesTLam (by decide) m

/-- The infinite family `T_1^(m) ∈ T_{21 + 3*m, 14 + 2*m}`. -/
abbrev t1Fam (m : ℕ) : SimpleGraph (Fin (21 + 3 * m)) :=
  buildFamGraph edgesT1 (by decide) m

/-- Base parent map for `T_lam` on `Fin 21`. -/
def parentTLam (v : Fin 21) : Fin 21 :=
  match v.val with
  | 0 => ⟨0, by omega⟩ | 1 => ⟨0, by omega⟩ | 2 => ⟨1, by omega⟩
  | 3 => ⟨1, by omega⟩ | 4 => ⟨1, by omega⟩ | 5 => ⟨0, by omega⟩
  | 6 => ⟨5, by omega⟩ | 7 => ⟨5, by omega⟩ | 8 => ⟨5, by omega⟩
  | 9 => ⟨0, by omega⟩ | 10 => ⟨9, by omega⟩ | 11 => ⟨9, by omega⟩
  | 12 => ⟨9, by omega⟩ | 13 => ⟨12, by omega⟩ | 14 => ⟨13, by omega⟩
  | 15 => ⟨13, by omega⟩ | 16 => ⟨13, by omega⟩ | 17 => ⟨12, by omega⟩
  | 18 => ⟨17, by omega⟩ | 19 => ⟨17, by omega⟩ | _ => ⟨17, by omega⟩

/-- Base parent map for `T_1` on `Fin 21`. -/
def parentT1 (v : Fin 21) : Fin 21 :=
  match v.val with
  | 0 => ⟨0, by omega⟩ | 1 => ⟨0, by omega⟩ | 2 => ⟨1, by omega⟩
  | 3 => ⟨1, by omega⟩ | 4 => ⟨3, by omega⟩ | 5 => ⟨3, by omega⟩
  | 6 => ⟨3, by omega⟩ | 7 => ⟨1, by omega⟩ | 8 => ⟨7, by omega⟩
  | 9 => ⟨7, by omega⟩ | 10 => ⟨7, by omega⟩ | 11 => ⟨0, by omega⟩
  | 12 => ⟨11, by omega⟩ | 13 => ⟨11, by omega⟩ | 14 => ⟨13, by omega⟩
  | 15 => ⟨13, by omega⟩ | 16 => ⟨13, by omega⟩ | 17 => ⟨11, by omega⟩
  | 18 => ⟨17, by omega⟩ | 19 => ⟨17, by omega⟩ | _ => ⟨17, by omega⟩

private lemma fam_connected_of_base (base : List (ℕ × ℕ))
    (hirr : ∀ u : Fin 21, adjListBool base u u = false) (pBase : Fin 21 → Fin 21)
    (hstepB : ∀ v : Fin 21, v.val ≠ 0 →
      adjListBool base v (pBase v) = true ∧ (pBase v).val < v.val) (m : ℕ) :
    (buildFamGraph base hirr m).Connected := by
  let G := buildFamGraph base hirr m
  let p : Fin (21 + 3 * m) → Fin (21 + 3 * m) := fun v =>
    if hv : v.val < 21 then ⟨(pBase ⟨v.val, hv⟩).val, by omega⟩
    else ⟨20 + 3 * ((v.val - 21) / 3), by omega⟩
  have hstep : ∀ v : Fin (21 + 3 * m), v.val ≠ 0 → G.Adj v (p v) ∧ (p v).val < v.val := by
    intro v hv0
    by_cases hv : v.val < 21
    · have hp : p v = ⟨(pBase ⟨v.val, hv⟩).val, by omega⟩ := by simp [p, hv]
      rw [hp]
      obtain ⟨hadj, hlt⟩ := hstepB ⟨v.val, hv⟩ hv0
      refine ⟨Or.inl ?_, hlt⟩
      have hpv : (pBase ⟨v.val, hv⟩).val < 21 := (pBase ⟨v.val, hv⟩).isLt
      simp [hv, hpv, hadj]
    · have hp : p v = ⟨20 + 3 * ((v.val - 21) / 3), by omega⟩ := by simp [p, hv]
      rw [hp]
      refine ⟨Or.inr (Or.inr ?_), by dsimp; omega⟩
      dsimp; omega
  have hto0 : ∀ k : ℕ, ∀ v : Fin (21 + 3 * m), v.val ≤ k → G.Reachable v 0 := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have : v = 0 := Fin.ext (Nat.eq_zero_of_le_zero hv)
      rw [this]
    | succ k ih =>
      intro v hv
      by_cases h0 : v.val = 0
      · have : v = 0 := Fin.ext h0; rw [this]
      · obtain ⟨hadj, hlt⟩ := hstep v h0
        exact hadj.reachable.trans (ih (p v) (by omega))
  exact {
    preconnected := fun u v => (hto0 (20 + 3 * m) u (by omega)).trans
      (hto0 (20 + 3 * m) v (by omega)).symm
    nonempty := ⟨0⟩
  }

/-- `tLamFam m` is connected for all `m : ℕ`. -/
theorem tLamFam_connected (m : ℕ) : (tLamFam m).Connected :=
  fam_connected_of_base edgesTLam (by decide) parentTLam (by decide) m

/-- `t1Fam m` is connected for all `m : ℕ`. -/
theorem t1Fam_connected (m : ℕ) : (t1Fam m).Connected :=
  fam_connected_of_base edgesT1 (by decide) parentT1 (by decide) m

/-- Closed-form degree function for `tLamFam m`. -/
def degTLamList : List ℕ :=
  [3, 4, 1, 1, 1, 4, 1, 1, 1, 4, 1, 1, 3, 4, 1, 1, 1, 4, 1, 1, 1]

/-- Closed-form degree function for `t1Fam m`. -/
def degT1List : List ℕ :=
  [2, 4, 1, 4, 1, 1, 1, 4, 1, 1, 1, 4, 1, 4, 1, 1, 1, 4, 1, 1, 1]

/-- Exact vertex degree of the `m`-th grafted tree. -/
def degFam (dBase : List ℕ) (m : ℕ) (u : Fin (21 + 3 * m)) : ℕ :=
  if u.val < 20 then dBase.getD u.val 0
  else if u.val < 20 + 3 * m ∧ u.val % 3 = 2 then 4
  else 1

private lemma fam_degree_eq (base : List (ℕ × ℕ)) (dBase : List ℕ)
    (hirr : ∀ u : Fin 21, adjListBool base u u = false)
    (hbase_deg : ∀ u : Fin 21,
      (Finset.univ.filter fun v : Fin 21 => adjListBool base u v = true).card =
        dBase.getD u.val 0)
    (hbase_20 : dBase.getD 20 0 = 1)
    (m : ℕ) (u : Fin (21 + 3 * m)) :
    (buildFamGraph base hirr m).degree u = degFam dBase m u := by
  classical
  let G := buildFamGraph base hirr m
  let baseNbrs : Finset (Fin (21 + 3 * m)) :=
    if h : u.val < 21 then
      (Finset.univ.filter fun v : Fin 21 => adjListBool base ⟨u.val, h⟩ v = true).image
        fun v => ⟨v.val, by omega⟩
    else ∅
  let tailNbrs : Finset (Fin (21 + 3 * m)) :=
    Finset.univ.filter fun v => tailAdjProp u.val v.val
  have hnf : G.neighborFinset u = baseNbrs ∪ tailNbrs := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, mem_union, tailNbrs, mem_filter, mem_univ, true_and]
    change famAdj base m u v ↔ _
    unfold famAdj
    by_cases hu : u.val < 21
    · simp only [baseNbrs, hu, dite_true, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        rcases h with hb | ht
        · left
          by_cases hv : v.val < 21
          · simp only [hv, dite_true] at hb
            exact ⟨⟨v.val, hv⟩, hb, Fin.ext rfl⟩
          · simp [hv] at hb
        · right; exact ht
      · intro h
        rcases h with ⟨w, hw, hwe⟩ | ht
        · left
          have hv : v.val = w.val := (congr_arg Fin.val hwe).symm
          have hvlt : v.val < 21 := by rw [hv]; exact w.isLt
          have hwe' : (⟨v.val, hvlt⟩ : Fin 21) = w := Fin.ext hv
          simp [hvlt, hwe', hw]
        · right; exact ht
    · simp only [baseNbrs, hu, dite_false, notMem_empty, false_or]
      simp
  have hdisj : Disjoint baseNbrs tailNbrs := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    by_cases hu : u.val < 21
    · simp only [baseNbrs, hu, dite_true, mem_image, mem_filter, mem_univ, true_and] at h1
      obtain ⟨w, _, hwe⟩ := h1
      have hvlt : v.val < 21 := by
        have := congr_arg Fin.val hwe; dsimp at this; omega
      simp only [tailNbrs, mem_filter, mem_univ, true_and] at h2
      unfold tailAdjProp at h2
      omega
    · simp [baseNbrs, hu] at h1
  have hbase_card : baseNbrs.card = if u.val < 21 then dBase.getD u.val 0 else 0 := by
    by_cases hu : u.val < 21
    · simp only [baseNbrs, hu, dite_true, ite_true]
      rw [Finset.card_image_of_injective _ (fun a b h =>
        Fin.ext (by have := congr_arg Fin.val h; exact this))]
      exact hbase_deg ⟨u.val, hu⟩
    · simp [baseNbrs, hu]
  have htail_card : tailNbrs.card =
      (if 20 ≤ u.val ∧ u.val < 20 + 3 * m ∧ u.val % 3 = 2 then 3 else 0) +
      (if 21 ≤ u.val then 1 else 0) := by
    have hsplit : tailNbrs =
        (Finset.univ.filter fun v : Fin (21 + 3 * m) =>
          20 ≤ u.val ∧ u.val % 3 = 2 ∧ u.val + 1 ≤ v.val ∧ v.val ≤ u.val + 3) ∪
        (Finset.univ.filter fun v : Fin (21 + 3 * m) =>
          20 ≤ v.val ∧ v.val % 3 = 2 ∧ v.val + 1 ≤ u.val ∧ u.val ≤ v.val + 3) := by
      ext v; simp [tailNbrs, tailAdjProp]
    have hdisjT : Disjoint
        (Finset.univ.filter fun v : Fin (21 + 3 * m) =>
          20 ≤ u.val ∧ u.val % 3 = 2 ∧ u.val + 1 ≤ v.val ∧ v.val ≤ u.val + 3)
        (Finset.univ.filter fun v : Fin (21 + 3 * m) =>
          20 ≤ v.val ∧ v.val % 3 = 2 ∧ v.val + 1 ≤ u.val ∧ u.val ≤ v.val + 3) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisjT]
    congr 1
    · by_cases hc : 20 ≤ u.val ∧ u.val < 20 + 3 * m ∧ u.val % 3 = 2
      · have heq : (Finset.univ.filter fun v : Fin (21 + 3 * m) =>
            20 ≤ u.val ∧ u.val % 3 = 2 ∧ u.val + 1 ≤ v.val ∧ v.val ≤ u.val + 3) =
            {⟨u.val + 1, by omega⟩, ⟨u.val + 2, by omega⟩, ⟨u.val + 3, by omega⟩} := by
          ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
          omega
        have h12 : (⟨u.val + 1, by omega⟩ : Fin (21 + 3 * m)) ≠ ⟨u.val + 2, by omega⟩ :=
          fun h => by have := congr_arg Fin.val h; dsimp at this; omega
        have h13 : (⟨u.val + 1, by omega⟩ : Fin (21 + 3 * m)) ≠ ⟨u.val + 3, by omega⟩ :=
          fun h => by have := congr_arg Fin.val h; dsimp at this; omega
        have h23 : (⟨u.val + 2, by omega⟩ : Fin (21 + 3 * m)) ≠ ⟨u.val + 3, by omega⟩ :=
          fun h => by have := congr_arg Fin.val h; dsimp at this; omega
        rw [heq, card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
        simp [hc]
      · have heq : (Finset.univ.filter fun v : Fin (21 + 3 * m) =>
            20 ≤ u.val ∧ u.val % 3 = 2 ∧ u.val + 1 ≤ v.val ∧
              v.val ≤ u.val + 3) = ∅ := by
          ext v; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          omega
        rw [heq, card_empty]; simp [hc]
    · by_cases hp : 21 ≤ u.val
      · let par : Fin (21 + 3 * m) := ⟨20 + 3 * ((u.val - 21) / 3), by omega⟩
        have heq : (Finset.univ.filter fun v : Fin (21 + 3 * m) =>
            20 ≤ v.val ∧ v.val % 3 = 2 ∧ v.val + 1 ≤ u.val ∧
              u.val ≤ v.val + 3) = {par} := by
          ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, par]
          omega
        rw [heq, card_singleton]; simp [hp]
      · have heq : (Finset.univ.filter fun v : Fin (21 + 3 * m) =>
            20 ≤ v.val ∧ v.val % 3 = 2 ∧ v.val + 1 ≤ u.val ∧
              u.val ≤ v.val + 3) = ∅ := by
          ext v; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          omega
        rw [heq, card_empty]; simp [hp]
  rw [← G.card_neighborFinset_eq_degree, hnf, Finset.card_union_of_disjoint hdisj,
    hbase_card, htail_card]
  unfold degFam
  by_cases h20 : u.val = 20
  · rw [h20, hbase_20]; split_ifs <;> omega
  · split_ifs <;> omega

/-- Exact vertex degree formula for `tLamFam m`. -/
theorem tLamFam_degree_eq (m : ℕ) (u : Fin (21 + 3 * m)) :
    (tLamFam m).degree u = degFam degTLamList m u :=
  fam_degree_eq edgesTLam degTLamList (by decide) (by decide) (by decide) m u

/-- Exact vertex degree formula for `t1Fam m`. -/
theorem t1Fam_degree_eq (m : ℕ) (u : Fin (21 + 3 * m)) :
    (t1Fam m).degree u = degFam degT1List m u :=
  fam_degree_eq edgesT1 degT1List (by decide) (by decide) (by decide) m u

/-- Maximum degree of `tLamFam m` is at most `4` (chemical tree). -/
theorem tLamFam_maxDeg_le4 (m : ℕ) (u : Fin (21 + 3 * m)) : (tLamFam m).degree u ≤ 4 := by
  rw [tLamFam_degree_eq]; unfold degFam
  by_cases h : u.val < 20
  · simp only [h, ite_true]
    have hbd : ∀ w : Fin 21, degTLamList.getD w.val 0 ≤ 4 := by decide
    exact hbd ⟨u.val, by omega⟩
  · simp only [h, ite_false]; split_ifs <;> omega

/-- Maximum degree of `t1Fam m` is at most `4` (chemical tree). -/
theorem t1Fam_maxDeg_le4 (m : ℕ) (u : Fin (21 + 3 * m)) : (t1Fam m).degree u ≤ 4 := by
  rw [t1Fam_degree_eq]; unfold degFam
  by_cases h : u.val < 20
  · simp only [h, ite_true]
    have hbd : ∀ w : Fin 21, degT1List.getD w.val 0 ≤ 4 := by decide
    exact hbd ⟨u.val, by omega⟩
  · simp only [h, ite_false]; split_ifs <;> omega

private lemma sum_degFam_eq (dBase : List ℕ) (m : ℕ)
    (hsum20 : ∑ w ∈ Finset.univ.filter (fun w : Fin 21 => w.val < 20),
      dBase.getD w.val 0 = 39) :
    ∑ u : Fin (21 + 3 * m), degFam dBase m u = 40 + 6 * m := by
  induction m with
  | zero =>
    have hsplit : (Finset.univ : Finset (Fin 21)) =
        (Finset.univ.filter fun w : Fin 21 => w.val < 20) ∪ {⟨20, by omega⟩} := by
      ext w
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      exact ⟨fun _ => by have := w.isLt; omega, fun _ => trivial⟩
    have hdisj : Disjoint (Finset.univ.filter fun w : Fin 21 => w.val < 20)
        {⟨20, by omega⟩} := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff] at h1 h2; omega
    have hsum_lt : ∑ w ∈ Finset.univ.filter (fun w : Fin 21 => w.val < 20),
        degFam dBase 0 w = 39 := by
      rw [← hsum20]
      apply sum_congr rfl; intro w hw
      have := (mem_filter.mp hw).2; simp [degFam, this]
    have hdeg20 : degFam dBase 0 ⟨20, by omega⟩ = 1 := by unfold degFam; simp
    calc ∑ u : Fin (21 + 3 * 0), degFam dBase 0 u
        = ∑ w : Fin 21, degFam dBase 0 w := rfl
      _ = ∑ w ∈ Finset.univ.filter (fun w : Fin 21 => w.val < 20), degFam dBase 0 w +
          degFam dBase 0 ⟨20, by omega⟩ := by
            conv_lhs => rw [hsplit]
            rw [sum_union hdisj, sum_singleton]
      _ = 39 + 1 := by rw [hsum_lt, hdeg20]
      _ = 40 + 6 * 0 := by omega
  | succ m ih =>
    have hcast : 21 + 3 * (m + 1) = (21 + 3 * m) + 3 := by omega
    let prev : Finset (Fin (21 + 3 * (m + 1))) :=
      Finset.univ.filter fun u => u.val < 21 + 3 * m
    let last : Fin (21 + 3 * (m + 1)) := ⟨20 + 3 * m, by omega⟩
    let n1 : Fin (21 + 3 * (m + 1)) := ⟨21 + 3 * m, by omega⟩
    let n2 : Fin (21 + 3 * (m + 1)) := ⟨22 + 3 * m, by omega⟩
    let n3 : Fin (21 + 3 * (m + 1)) := ⟨23 + 3 * m, by omega⟩
    have hpart : (Finset.univ : Finset (Fin (21 + 3 * (m + 1)))) = prev ∪ {n1, n2, n3} := by
      ext u; simp only [prev, n1, n2, n3, mem_union, mem_filter, mem_univ, true_and,
        mem_insert, mem_singleton, Fin.ext_iff]
      exact ⟨fun _ => by have := u.isLt; omega, fun _ => trivial⟩
    have hdisj : Disjoint prev {n1, n2, n3} := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [prev, n1, n2, n3, mem_filter, mem_univ, true_and, mem_insert,
        mem_singleton, Fin.ext_iff] at h1 h2; omega
    have h12 : n1 ≠ n2 := fun h => by have := congr_arg Fin.val h; dsimp [n1, n2] at this; omega
    have h13 : n1 ≠ n3 := fun h => by have := congr_arg Fin.val h; dsimp [n1, n3] at this; omega
    have h23 : n2 ≠ n3 := fun h => by have := congr_arg Fin.val h; dsimp [n2, n3] at this; omega
    have htail_sum : ∑ u ∈ ({n1, n2, n3} : Finset _), degFam dBase (m + 1) u = 3 := by
      rw [sum_insert (by simp [h12, h13]), sum_pair h23]
      have hd1 : degFam dBase (m + 1) n1 = 1 := by unfold degFam; dsimp [n1]; split_ifs <;> omega
      have hd2 : degFam dBase (m + 1) n2 = 1 := by unfold degFam; dsimp [n2]; split_ifs <;> omega
      have hd3 : degFam dBase (m + 1) n3 = 1 := by unfold degFam; dsimp [n3]; split_ifs <;> omega
      omega
    have hprev_sum : ∑ u ∈ prev, degFam dBase (m + 1) u =
        ∑ w : Fin (21 + 3 * m), degFam dBase m w + 3 := by
      have hbij : ∑ u ∈ prev, degFam dBase (m + 1) u =
          ∑ w : Fin (21 + 3 * m), degFam dBase (m + 1) ⟨w.val, by omega⟩ := by
        refine Finset.sum_bij (fun u hu => ⟨u.val, (mem_filter.mp hu).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; exact this)
        · intro w _; exact ⟨⟨w.val, by omega⟩,
            mem_filter.mpr ⟨mem_univ _, w.isLt⟩, rfl⟩
        · intro _ _; rfl
      rw [hbij]
      let wlast : Fin (21 + 3 * m) := ⟨20 + 3 * m, by omega⟩
      have hdiff : ∀ w : Fin (21 + 3 * m),
          degFam dBase (m + 1) ⟨w.val, by omega⟩ =
          degFam dBase m w + if w = wlast then 3 else 0 := by
        intro w
        by_cases hw : w = wlast
        · subst hw
          have h1 : degFam dBase (m + 1) ⟨(20 + 3 * m : ℕ), by omega⟩ = 4 := by
            unfold degFam; dsimp; split_ifs <;> omega
          have h2 : degFam dBase m wlast = 1 := by
            unfold degFam; dsimp [wlast]; split_ifs <;> omega
          rw [h1, h2]; simp
        · have hne : w.val ≠ 20 + 3 * m := fun h => hw (Fin.ext h)
          have heq : degFam dBase (m + 1) ⟨w.val, by omega⟩ = degFam dBase m w := by
            unfold degFam; dsimp; split_ifs <;> omega
          rw [heq]; simp [hw]
      simp_rw [hdiff, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [hpart, sum_union hdisj, hprev_sum, htail_sum, ih]
    omega

private lemma leafCount_degFam_eq (dBase : List ℕ) (m : ℕ)
    (hl20 : (Finset.univ.filter fun w : Fin 21 =>
      w.val < 20 ∧ dBase.getD w.val 0 = 1).card = 13) :
    (Finset.univ.filter fun u : Fin (21 + 3 * m) => degFam dBase m u = 1).card = 14 + 2 * m := by
  induction m with
  | zero =>
    have hsplit : (Finset.univ.filter fun u : Fin 21 => degFam dBase 0 u = 1) =
        (Finset.univ.filter fun w : Fin 21 => w.val < 20 ∧ dBase.getD w.val 0 = 1) ∪
        {⟨20, by omega⟩} := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, Fin.ext_iff, degFam]
      by_cases h : w.val < 20
      · simp [h]; omega
      · have hw : w.val = 20 := by omega
        simp [hw]
    have hdisj : Disjoint
        (Finset.univ.filter fun w : Fin 21 => w.val < 20 ∧ dBase.getD w.val 0 = 1)
        {⟨20, by omega⟩} := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff] at h1 h2; omega
    rw [hsplit, card_union_of_disjoint hdisj, hl20, card_singleton]
  | succ m ih =>
    let wlast : Fin (21 + 3 * (m + 1)) := ⟨20 + 3 * m, by omega⟩
    let n1 : Fin (21 + 3 * (m + 1)) := ⟨21 + 3 * m, by omega⟩
    let n2 : Fin (21 + 3 * (m + 1)) := ⟨22 + 3 * m, by omega⟩
    let n3 : Fin (21 + 3 * (m + 1)) := ⟨23 + 3 * m, by omega⟩
    let Sprev := (Finset.univ.filter fun w : Fin (21 + 3 * m) => degFam dBase m w = 1).erase
      ⟨20 + 3 * m, by omega⟩
    have hw_mem : (⟨20 + 3 * m, by omega⟩ : Fin (21 + 3 * m)) ∈
        Finset.univ.filter fun w : Fin (21 + 3 * m) => degFam dBase m w = 1 := by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      unfold degFam; dsimp; split_ifs <;> omega
    let Semb := Sprev.image fun w : Fin (21 + 3 * m) =>
      (⟨w.val, by omega⟩ : Fin (21 + 3 * (m + 1)))
    have hcard_emb : Semb.card = 14 + 2 * m - 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h =>
        Fin.ext (by have := congr_arg Fin.val h; exact this)), card_erase_of_mem hw_mem, ih]
    have hpart : (Finset.univ.filter fun u : Fin (21 + 3 * (m + 1)) => degFam dBase (m + 1) u = 1) =
        Semb ∪ {n1, n2, n3} := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_union, Semb, Sprev, mem_image, mem_erase,
        mem_insert, mem_singleton, Fin.ext_iff, n1, n2, n3]
      constructor
      · intro hu
        by_cases hlt : u.val < 21 + 3 * m
        · left
          have hne : u.val ≠ 20 + 3 * m := by
            intro heq
            unfold degFam at hu; rw [heq] at hu; split_ifs at hu <;> omega
          have hm : degFam dBase m ⟨u.val, hlt⟩ = 1 := by
            unfold degFam at hu ⊢; dsimp at hu ⊢; split_ifs at hu ⊢ <;> omega
          exact ⟨⟨u.val, hlt⟩, ⟨fun h => hne (congr_arg Fin.val h), hm⟩, rfl⟩
        · right; omega
      · intro h
        rcases h with ⟨w, ⟨hne, hw⟩, hwu⟩ | htail
        · have hne' : w.val ≠ 20 + 3 * m := fun h => hne (Fin.ext h)
          unfold degFam at hw ⊢; rw [← hwu]; split_ifs at hw ⊢ <;> omega
        · rcases htail with h | h | h <;> (unfold degFam; rw [h]; split_ifs <;> omega)
    have hdisj : Disjoint Semb {n1, n2, n3} := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [Semb, mem_image, mem_insert, mem_singleton, Fin.ext_iff, n1, n2, n3] at h1 h2
      obtain ⟨w, _, hwu⟩ := h1; omega
    have h12 : n1 ≠ n2 := fun h => by have := congr_arg Fin.val h; dsimp [n1, n2] at this; omega
    have h13 : n1 ≠ n3 := fun h => by have := congr_arg Fin.val h; dsimp [n1, n3] at this; omega
    have h23 : n2 ≠ n3 := fun h => by have := congr_arg Fin.val h; dsimp [n2, n3] at this; omega
    have h3 : ({n1, n2, n3} : Finset _).card = 3 := by
      rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    rw [hpart, card_union_of_disjoint hdisj, hcard_emb, h3]; omega

/-- `tLamFam m` is a Mathlib `SimpleGraph.IsTree` for every `m : ℕ`. -/
theorem tLamFam_isTree (m : ℕ) : (tLamFam m).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨tLamFam_connected m, ?_⟩
  have hsum : ∑ u : Fin (21 + 3 * m), (tLamFam m).degree u = 40 + 6 * m := by
    simp_rw [tLamFam_degree_eq m]
    exact sum_degFam_eq degTLamList m (by decide)
  have h2e := (tLamFam m).sum_degrees_eq_twice_card_edges
  have hcard : (tLamFam m).edgeFinset.card = 20 + 3 * m := by omega
  have hnat : Nat.card (tLamFam m).edgeSet = (tLamFam m).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hnat, hcard, Nat.card_eq_fintype_card, Fintype.card_fin]; omega

/-- `t1Fam m` is a Mathlib `SimpleGraph.IsTree` for every `m : ℕ`. -/
theorem t1Fam_isTree (m : ℕ) : (t1Fam m).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨t1Fam_connected m, ?_⟩
  have hsum : ∑ u : Fin (21 + 3 * m), (t1Fam m).degree u = 40 + 6 * m := by
    simp_rw [t1Fam_degree_eq m]
    exact sum_degFam_eq degT1List m (by decide)
  have h2e := (t1Fam m).sum_degrees_eq_twice_card_edges
  have hcard : (t1Fam m).edgeFinset.card = 20 + 3 * m := by omega
  have hnat : Nat.card (t1Fam m).edgeSet = (t1Fam m).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hnat, hcard, Nat.card_eq_fintype_card, Fintype.card_fin]; omega

/-- `tLamFam m` has exactly `14 + 2 * m` leaves for every `m : ℕ`. -/
theorem tLamFam_leafCount (m : ℕ) :
    (Finset.univ.filter fun u : Fin (21 + 3 * m) => (tLamFam m).degree u = 1).card = 14 + 2 * m :=
  by
  simp_rw [tLamFam_degree_eq m]
  exact leafCount_degFam_eq degTLamList m (by decide)

/-- `t1Fam m` has exactly `14 + 2 * m` leaves for every `m : ℕ`. -/
theorem t1Fam_leafCount (m : ℕ) :
    (Finset.univ.filter fun u : Fin (21 + 3 * m) => (t1Fam m).degree u = 1).card = 14 + 2 * m := by
  simp_rw [t1Fam_degree_eq m]
  exact leafCount_degFam_eq degT1List m (by decide)

/-! ### Exact Edge-Sum Evaluation for All `m : ℕ` -/

private def baseSym2 (base : List (ℕ × ℕ)) (m : ℕ) : Finset (Sym2 (Fin (21 + 3 * m))) :=
  (base.map fun e => s((⟨e.1 % 21, by omega⟩ : Fin (21 + 3 * m)),
                       (⟨e.2 % 21, by omega⟩ : Fin (21 + 3 * m)))).toFinset

private def tailSym2 (m : ℕ) : Finset (Sym2 (Fin (21 + 3 * m))) :=
  (Finset.Ico 21 (21 + 3 * m)).image fun v : ℕ =>
    s((⟨(20 + 3 * ((v - 21) / 3)) % (21 + 3 * m), Nat.mod_lt _ (by omega)⟩ : Fin (21 + 3 * m)),
      (⟨v % (21 + 3 * m), Nat.mod_lt _ (by omega)⟩ : Fin (21 + 3 * m)))

private lemma fam_edgeFinset_eq (base : List (ℕ × ℕ))
    (hirr : ∀ u : Fin 21, adjListBool base u u = false)
    (hmatch : ∀ u v : Fin 21, adjListBool base u v = true ↔
      s(u, v) ∈ (base.map fun e => s((⟨e.1 % 21, Nat.mod_lt _ (by omega)⟩ : Fin 21),
                                      (⟨e.2 % 21, Nat.mod_lt _ (by omega)⟩ : Fin 21))).toFinset)
    (m : ℕ) :
    (buildFamGraph base hirr m).edgeFinset = baseSym2 base m ∪ tailSym2 m := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_union]
    change famAdj base m u v ↔ _
    unfold famAdj
    constructor
    · intro h
      rcases h with hb | ht
      · left
        by_cases huv : u.val < 21 ∧ v.val < 21
        · simp only [huv] at hb
          have hm := (hmatch ⟨u.val, huv.1⟩ ⟨v.val, huv.2⟩).mp hb
          simp only [List.mem_toFinset, List.mem_map] at hm
          obtain ⟨p, hp, hpeq⟩ := hm
          simp only [baseSym2, List.mem_toFinset, List.mem_map]
          refine ⟨p, hp, ?_⟩
          have hpair := Sym2.eq_iff.mp hpeq
          apply Sym2.eq_iff.mpr
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            exact ⟨Fin.ext (by have := congr_arg Fin.val h1; exact this),
                   Fin.ext (by have := congr_arg Fin.val h2; exact this)⟩
          · right
            exact ⟨Fin.ext (by have := congr_arg Fin.val h1; exact this),
                   Fin.ext (by have := congr_arg Fin.val h2; exact this)⟩
        · simp [huv] at hb
      · right
        simp only [tailSym2, mem_image, mem_Ico]
        rcases ht with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · refine ⟨v.val, ⟨by omega, v.isLt⟩, ?_⟩
          have hpar : 20 + 3 * ((v.val - 21) / 3) = u.val := by omega
          apply Sym2.eq_iff.mpr; left
          exact ⟨Fin.ext (by dsimp; rw [hpar]; exact Nat.mod_eq_of_lt u.isLt),
                 Fin.ext (by dsimp; exact Nat.mod_eq_of_lt v.isLt)⟩
        · refine ⟨u.val, ⟨by omega, u.isLt⟩, ?_⟩
          have hpar : 20 + 3 * ((u.val - 21) / 3) = v.val := by omega
          apply Sym2.eq_iff.mpr; right
          exact ⟨Fin.ext (by dsimp; rw [hpar]; exact Nat.mod_eq_of_lt v.isLt),
                 Fin.ext (by dsimp; exact Nat.mod_eq_of_lt u.isLt)⟩
    · intro h
      rcases h with hb | ht
      · left
        simp only [baseSym2, List.mem_toFinset, List.mem_map] at hb
        obtain ⟨p, hp, hpeq⟩ := hb
        have hpair := Sym2.eq_iff.mp hpeq
        have huv : u.val < 21 ∧ v.val < 21 := by
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (have := congr_arg Fin.val h1; have := congr_arg Fin.val h2; dsimp at *; omega)
        simp only [huv]
        apply (hmatch ⟨u.val, huv.1⟩ ⟨v.val, huv.2⟩).mpr
        simp only [List.mem_toFinset, List.mem_map]
        refine ⟨p, hp, ?_⟩
        apply Sym2.eq_iff.mpr
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          exact ⟨Fin.ext (by have := congr_arg Fin.val h1; exact this),
                 Fin.ext (by have := congr_arg Fin.val h2; exact this)⟩
        · right
          exact ⟨Fin.ext (by have := congr_arg Fin.val h1; exact this),
                 Fin.ext (by have := congr_arg Fin.val h2; exact this)⟩
      · right
        simp only [tailSym2, mem_image, mem_Ico] at ht
        obtain ⟨k, ⟨hk1, hk2⟩, hkeq⟩ := ht
        have hpair := Sym2.eq_iff.mp hkeq
        have hkmod : k % (21 + 3 * m) = k := Nat.mod_eq_of_lt hk2
        have hpmod : (20 + 3 * ((k - 21) / 3)) % (21 + 3 * m) = 20 + 3 * ((k - 21) / 3) :=
          Nat.mod_eq_of_lt (by omega)
        unfold tailAdjProp
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (have := congr_arg Fin.val h1; have := congr_arg Fin.val h2; dsimp at *; omega)

private lemma disjoint_base_tail (base : List (ℕ × ℕ)) (m : ℕ) :
    Disjoint (baseSym2 base m) (tailSym2 m) := by
  rw [Finset.disjoint_left]; intro e h1 h2
  simp only [baseSym2, List.mem_toFinset, List.mem_map] at h1
  simp only [tailSym2, mem_image, mem_Ico] at h2
  obtain ⟨p, _, hpeq⟩ := h1
  obtain ⟨k, ⟨hk1, hk2⟩, hkeq⟩ := h2
  have heq := hpeq.trans hkeq.symm
  have hkmod : k % (21 + 3 * m) = k := Nat.mod_eq_of_lt hk2
  have hpmod : (20 + 3 * ((k - 21) / 3)) % (21 + 3 * m) = 20 + 3 * ((k - 21) / 3) :=
    Nat.mod_eq_of_lt (by omega)
  rcases Sym2.eq_iff.mp heq with ⟨a, b⟩ | ⟨a, b⟩ <;>
    (have := congr_arg Fin.val a; have := congr_arg Fin.val b; dsimp at *; omega)

private lemma sum_tail_eq (dBase : List ℕ) (m : ℕ) (lam : ℝ) :
    ∑ e ∈ tailSym2 m, Sym2.lift
      ⟨fun u v => eusEdgeWeight lam (degFam dBase m u) (degFam dBase m v),
        fun _ _ => by dsimp only; exact eusEdgeWeight_comm lam _ _⟩ e =
    if m = 0 then 0
    else ((m - 1 : ℕ) : ℝ) * eusEdgeWeight lam 4 4 +
      ((2 * m + 1 : ℕ) : ℝ) * eusEdgeWeight lam 4 1 := by
  let f : ℕ → Sym2 (Fin (21 + 3 * m)) := fun v =>
    s((⟨(20 + 3 * ((v - 21) / 3)) % (21 + 3 * m), Nat.mod_lt _ (by omega)⟩ : Fin (21 + 3 * m)),
      (⟨v % (21 + 3 * m), Nat.mod_lt _ (by omega)⟩ : Fin (21 + 3 * m)))
  have hinj : Set.InjOn f (Finset.Ico 21 (21 + 3 * m) : Set ℕ) := by
    intro a ha b hb hab
    simp only [mem_coe, mem_Ico] at ha hb
    have ham := Nat.mod_eq_of_lt ha.2
    have hbm := Nat.mod_eq_of_lt hb.2
    have hap : (20 + 3 * ((a - 21) / 3)) % (21 + 3 * m) = 20 + 3 * ((a - 21) / 3) :=
      Nat.mod_eq_of_lt (by omega)
    have hbp : (20 + 3 * ((b - 21) / 3)) % (21 + 3 * m) = 20 + 3 * ((b - 21) / 3) :=
      Nat.mod_eq_of_lt (by omega)
    rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (have := congr_arg Fin.val h1; have := congr_arg Fin.val h2; dsimp at *; omega)
  change ∑ e ∈ (Finset.Ico 21 (21 + 3 * m)).image f, _ = _
  rw [Finset.sum_image hinj]
  have hval : ∀ v ∈ Finset.Ico 21 (21 + 3 * m),
      Sym2.lift ⟨fun u v => eusEdgeWeight lam (degFam dBase m u) (degFam dBase m v),
        fun _ _ => by dsimp only; exact eusEdgeWeight_comm lam _ _⟩ (f v) =
      eusEdgeWeight lam 4 (if v < 20 + 3 * m ∧ v % 3 = 2 then 4 else 1) := by
    intro v hv
    simp only [mem_Ico] at hv
    simp only [f, Sym2.lift_mk]
    have hmod : v % (21 + 3 * m) = v := Nat.mod_eq_of_lt hv.2
    have hpmod : (20 + 3 * ((v - 21) / 3)) % (21 + 3 * m) = 20 + 3 * ((v - 21) / 3) :=
      Nat.mod_eq_of_lt (by omega)
    have hpfin : (⟨(20 + 3 * ((v - 21) / 3)) % (21 + 3 * m), Nat.mod_lt _ (by omega)⟩ :
        Fin (21 + 3 * m)) = ⟨20 + 3 * ((v - 21) / 3), by omega⟩ := Fin.ext hpmod
    have hvfin : (⟨v % (21 + 3 * m), Nat.mod_lt _ (by omega)⟩ :
        Fin (21 + 3 * m)) = ⟨v, hv.2⟩ := Fin.ext hmod
    have hpar : degFam dBase m ⟨20 + 3 * ((v - 21) / 3), by omega⟩ = 4 := by
      unfold degFam; dsimp; split_ifs <;> omega
    have hvdeg : degFam dBase m ⟨v, hv.2⟩ =
        if v < 20 + 3 * m ∧ v % 3 = 2 then 4 else 1 := by
      unfold degFam; dsimp; split_ifs <;> omega
    rw [hpfin, hvfin, hpar, hvdeg]
  rw [Finset.sum_congr rfl hval]
  clear hinj hval f
  cases m with
  | zero => simp
  | succ m =>
    have hsum_aux : ∀ k : ℕ, k ≤ m →
        ∑ v ∈ Finset.Ico 21 (21 + 3 * (k + 1)),
          eusEdgeWeight lam 4 (if v < 20 + 3 * (m + 1) ∧ v % 3 = 2 then 4 else 1) =
        (k : ℝ) * eusEdgeWeight lam 4 4 + (2 * (k : ℝ) + 2) * eusEdgeWeight lam 4 1 +
          if k = m then eusEdgeWeight lam 4 1 else eusEdgeWeight lam 4 4 := by
      intro k hk
      induction k with
      | zero =>
        have hset : Finset.Ico 21 (21 + 3 * 1) = {21, 22, 23} := by
          ext v; simp only [mem_Ico, mem_insert, mem_singleton]; omega
        rw [hset, sum_insert (by simp), sum_pair (by norm_num)]
        by_cases h0 : 0 = m
        · subst h0; simp; ring
        · have h23 : 23 < 20 + 3 * (m + 1) ∧ 23 % 3 = 2 := by omega
          simp [h23, h0]; ring
      | succ k ih =>
        have hne : k ≠ m := by omega
        have hpart : Finset.Ico 21 (21 + 3 * (k + 2)) =
            Finset.Ico 21 (21 + 3 * (k + 1)) ∪ {21 + 3 * (k + 1), 22 + 3 * (k + 1),
              23 + 3 * (k + 1)} := by
          ext v; simp only [mem_Ico, mem_union, mem_insert, mem_singleton]; omega
        have hdisj : Disjoint (Finset.Ico 21 (21 + 3 * (k + 1)))
            {21 + 3 * (k + 1), 22 + 3 * (k + 1), 23 + 3 * (k + 1)} := by
          rw [Finset.disjoint_left]; intro v h1 h2
          simp only [mem_Ico, mem_insert, mem_singleton] at h1 h2; omega
        have hne_ite : (if k = m then eusEdgeWeight lam 4 1 else eusEdgeWeight lam 4 4) =
            eusEdgeWeight lam 4 4 := ite_eq_right_iff.mpr fun h => absurd h hne
        rw [hpart, Finset.sum_union hdisj, ih (by omega), hne_ite]
        rw [sum_insert (by simp), sum_pair (by omega)]
        by_cases heq : k + 1 = m
        · subst heq
          simp only [ite_true,
            show ¬(21 + 3 * (k + 1) < 20 + 3 * (k + 1 + 1) ∧
              (21 + 3 * (k + 1)) % 3 = 2) by omega,
            show ¬(22 + 3 * (k + 1) < 20 + 3 * (k + 1 + 1) ∧
              (22 + 3 * (k + 1)) % 3 = 2) by omega,
            show ¬(23 + 3 * (k + 1) < 20 + 3 * (k + 1 + 1) ∧
              (23 + 3 * (k + 1)) % 3 = 2) by omega,
            ite_false]
          push_cast; ring
        · have h3 : 23 + 3 * (k + 1) < 20 + 3 * (m + 1) ∧
              (23 + 3 * (k + 1)) % 3 = 2 := by omega
          simp [h3, heq]; ring
    have := hsum_aux m le_rfl
    simp only [ite_true, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false] at this ⊢
    rw [this]; push_cast; ring

private lemma baseSym2_nodup (base : List (ℕ × ℕ)) (m : ℕ)
    (hnd : (base.map fun e => s((⟨e.1 % 21, Nat.mod_lt _ (by omega)⟩ : Fin 21),
                                (⟨e.2 % 21, Nat.mod_lt _ (by omega)⟩ : Fin 21))).Nodup) :
    (base.map fun e => s((⟨e.1 % 21, by omega⟩ : Fin (21 + 3 * m)),
                         (⟨e.2 % 21, by omega⟩ : Fin (21 + 3 * m)))).Nodup := by
  let emb : Sym2 (Fin 21) → Sym2 (Fin (21 + 3 * m)) :=
    Sym2.map fun w => ⟨w.val, by omega⟩
  have hinj : Function.Injective emb :=
    Sym2.map.injective fun a b h => Fin.ext (by have := congr_arg Fin.val h; exact this)
  have heq : (base.map fun e => s((⟨e.1 % 21, by omega⟩ : Fin (21 + 3 * m)),
                                  (⟨e.2 % 21, by omega⟩ : Fin (21 + 3 * m)))) =
      (base.map fun e => s((⟨e.1 % 21, Nat.mod_lt _ (by omega)⟩ : Fin 21),
                           (⟨e.2 % 21, Nat.mod_lt _ (by omega)⟩ : Fin 21))).map emb := by
    simp [List.map_map, emb, Function.comp_def]
  rw [heq]
  exact hnd.map hinj

/-- Exact closed form of `varEUSIndex (tLamFam m) lam` for all `m : ℕ` and `lam : ℝ`. -/
theorem varEUSIndex_tLamFam_eq (m : ℕ) (lam : ℝ) :
    varEUSIndex (tLamFam m) lam =
      fVarTLam lam + (m : ℝ) * (eusEdgeWeight lam 4 4 + 2 * eusEdgeWeight lam 4 1) := by
  unfold varEUSIndex
  rw [fam_edgeFinset_eq edgesTLam (by decide) (by decide) m,
    Finset.sum_union (disjoint_base_tail edgesTLam m)]
  simp_rw [tLamFam_degree_eq m]
  rw [sum_tail_eq degTLamList m lam]
  unfold baseSym2
  rw [List.sum_toFinset _ (baseSym2_nodup edgesTLam m (by decide))]
  cases m with
  | zero =>
    simp only [edgesTLam, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Sym2.lift_mk, Nat.cast_zero, zero_mul, ite_true]
    simp only [degFam, degTLamList, List.getD]; norm_num
    unfold fVarTLam
    rw [eusEdgeWeight_comm lam 4 1, eusEdgeWeight_comm lam 4 3]
    ring
  | succ m =>
    have h20lt : 20 < 20 + 3 * (m + 1) := by omega
    simp only [edgesTLam, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Sym2.lift_mk, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    simp only [degFam, degTLamList, List.getD, h20lt]; norm_num
    unfold fVarTLam
    rw [eusEdgeWeight_comm lam 4 1, eusEdgeWeight_comm lam 4 3]
    ring

/-- Exact closed form of `varEUSIndex (t1Fam m) lam` for all `m : ℕ` and `lam : ℝ`. -/
theorem varEUSIndex_t1Fam_eq (m : ℕ) (lam : ℝ) :
    varEUSIndex (t1Fam m) lam =
      fVarT1 lam + (m : ℝ) * (eusEdgeWeight lam 4 4 + 2 * eusEdgeWeight lam 4 1) := by
  unfold varEUSIndex
  rw [fam_edgeFinset_eq edgesT1 (by decide) (by decide) m,
    Finset.sum_union (disjoint_base_tail edgesT1 m)]
  simp_rw [t1Fam_degree_eq m]
  rw [sum_tail_eq degT1List m lam]
  unfold baseSym2
  rw [List.sum_toFinset _ (baseSym2_nodup edgesT1 m (by decide))]
  cases m with
  | zero =>
    simp only [edgesT1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Sym2.lift_mk, Nat.cast_zero, zero_mul, ite_true]
    simp only [degFam, degT1List, List.getD]; norm_num
    unfold fVarT1
    rw [eusEdgeWeight_comm lam 4 1]
    ring
  | succ m =>
    have h20lt : 20 < 20 + 3 * (m + 1) := by omega
    simp only [edgesT1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Sym2.lift_mk, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    simp only [degFam, degT1List, List.getD, h20lt]; norm_num
    unfold fVarT1
    rw [eusEdgeWeight_comm lam 4 1]
    ring

/-- The index difference between `t1Fam m` and `tLamFam m` is independent of `m`. -/
theorem varEUSIndex_fam_diff (m : ℕ) (lam : ℝ) :
    varEUSIndex (t1Fam m) lam - varEUSIndex (tLamFam m) lam =
      2 * (eusEdgeWeight lam 2 4 + 2 * eusEdgeWeight lam 4 4 - 3 * eusEdgeWeight lam 3 4) := by
  rw [varEUSIndex_t1Fam_eq, varEUSIndex_tLamFam_eq]
  unfold fVarT1 fVarTLam
  ring

/-! ### Exact Phase Transition Theorem (All `m : ℕ`, All `λ > -2`) -/

private lemma dflip_sign (lam : ℝ) (hl : -2 < lam) :
    let d := eusEdgeWeight lam 2 4 + 2 * eusEdgeWeight lam 4 4 - 3 * eusEdgeWeight lam 3 4
    (lam < lambdaCrit → d < 0) ∧
    (lam = lambdaCrit → d = 0) ∧
    (lambdaCrit < lam → 0 < d) := by
  intro d
  have h1 : (2 : ℝ) ^ 2 + (4 : ℝ) ^ 2 + lam * 2 * 4 = 20 + 8 * lam := by ring
  have h2 : (4 : ℝ) ^ 2 + (4 : ℝ) ^ 2 + lam * 4 * 4 = 32 + 16 * lam := by ring
  have h3 : (3 : ℝ) ^ 2 + (4 : ℝ) ^ 2 + lam * 3 * 4 = 25 + 12 * lam := by ring
  have hp1 : 0 < 20 + 8 * lam := by linarith
  have hp2 : 0 < 32 + 16 * lam := by linarith
  have hp3 : 0 < 25 + 12 * lam := by linarith
  have hsq1 : Real.sqrt (20 + 8 * lam) ^ 2 = 20 + 8 * lam := Real.sq_sqrt (le_of_lt hp1)
  have hsq2 : Real.sqrt (32 + 16 * lam) ^ 2 = 32 + 16 * lam := Real.sq_sqrt (le_of_lt hp2)
  have hsq3 : Real.sqrt (25 + 12 * lam) ^ 2 = 25 + 12 * lam := Real.sq_sqrt (le_of_lt hp3)
  have hL_pos : 0 < Real.sqrt (20 + 8 * lam) + 2 * Real.sqrt (32 + 16 * lam) := by positivity
  have hR_pos : 0 < 3 * Real.sqrt (25 + 12 * lam) := by positivity
  have hP_pos : 0 < 77 + 36 * lam := by linarith
  have hprod_sq : (Real.sqrt (20 + 8 * lam) * Real.sqrt (32 + 16 * lam)) ^ 2 =
      64 * (10 + 9 * lam + 2 * lam ^ 2) := by
    rw [mul_pow, hsq1, hsq2]; ring
  have hLHS_sq_diff :
      (4 * (Real.sqrt (20 + 8 * lam) * Real.sqrt (32 + 16 * lam))) ^ 2 - (77 + 36 * lam) ^ 2 =
        752 * (lam - lambdaCrit) * (lam - lambdaCrit2) := by
    have hmul : (4 * (Real.sqrt (20 + 8 * lam) * Real.sqrt (32 + 16 * lam))) ^ 2 =
        1024 * (10 + 9 * lam + 2 * lam ^ 2) := by
      rw [mul_pow, hprod_sq]; ring
    rw [hmul]
    unfold lambdaCrit lambdaCrit2
    have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hr2_lt : lambdaCrit2 < -2 := by
    unfold lambdaCrit2
    have hs : (374 / 100 : ℝ) < Real.sqrt 14 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 14 by norm_num), Real.sqrt_nonneg 14]
    linarith
  have hfactor_pos : 0 < lam - lambdaCrit2 := by linarith
  have hD_eq : d = Real.sqrt (20 + 8 * lam) + 2 * Real.sqrt (32 + 16 * lam) -
      3 * Real.sqrt (25 + 12 * lam) := by
    dsimp [d]; unfold eusEdgeWeight
    have e1 : (2 : ℝ) ^ 2 + (4 : ℝ) ^ 2 + lam * 2 * 4 = 20 + 8 * lam := by ring
    have e2 : (4 : ℝ) ^ 2 + (4 : ℝ) ^ 2 + lam * 4 * 4 = 32 + 16 * lam := by ring
    have e3 : (3 : ℝ) ^ 2 + (4 : ℝ) ^ 2 + lam * 3 * 4 = 25 + 12 * lam := by ring
    push_cast; rw [e1, e2, e3]
  have hLsq_sub_Rsq :
      (Real.sqrt (20 + 8 * lam) + 2 * Real.sqrt (32 + 16 * lam)) ^ 2 -
        (3 * Real.sqrt (25 + 12 * lam)) ^ 2 =
      4 * (Real.sqrt (20 + 8 * lam) * Real.sqrt (32 + 16 * lam)) - (77 + 36 * lam) := by
    nlinarith [hsq1, hsq2, hsq3]
  have hsqrt_nn : 0 ≤ Real.sqrt (20 + 8 * lam) * Real.sqrt (32 + 16 * lam) := by positivity
  set L : ℝ := Real.sqrt (20 + 8 * lam) + 2 * Real.sqrt (32 + 16 * lam)
  set R : ℝ := 3 * Real.sqrt (25 + 12 * lam)
  set A : ℝ := 4 * (Real.sqrt (20 + 8 * lam) * Real.sqrt (32 + 16 * lam))
  set B : ℝ := 77 + 36 * lam
  have hA_nn : 0 ≤ A := by positivity
  have hB_pos : 0 < B := hP_pos
  have hL_pos' : 0 < L := hL_pos
  have hR_pos' : 0 < R := hR_pos
  have hD_eq' : d = L - R := hD_eq
  have hLR : L ^ 2 - R ^ 2 = A - B := hLsq_sub_Rsq
  have hAB : A ^ 2 - B ^ 2 = 752 * (lam - lambdaCrit) * (lam - lambdaCrit2) := hLHS_sq_diff
  refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
  · have hmul : 752 * (lam - lambdaCrit) * (lam - lambdaCrit2) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hlt)) hfactor_pos
    have hneg : A ^ 2 < B ^ 2 := by linarith [hAB, hmul]
    have hAB_lt : A < B := (sq_lt_sq₀ hA_nn (le_of_lt hB_pos)).mp hneg
    have hLR_lt : L ^ 2 < R ^ 2 := by linarith [hLR, hAB_lt]
    have : L < R := (sq_lt_sq₀ (le_of_lt hL_pos') (le_of_lt hR_pos')).mp hLR_lt
    linarith [hD_eq']
  · have hzero : A ^ 2 = B ^ 2 := by
      have : A ^ 2 - B ^ 2 = 0 := by rw [hAB, heq]; ring
      linarith
    have hAB_eq : A = B := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzero with h | h
      · exact h
      · linarith
    have hLR_eq : L ^ 2 = R ^ 2 := by linarith [hLR, hAB_eq]
    have : L = R := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hLR_eq with h | h
      · exact h
      · linarith
    linarith [hD_eq']
  · have hmul : 0 < 752 * (lam - lambdaCrit) * (lam - lambdaCrit2) :=
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr hgt)) hfactor_pos
    have hpos : B ^ 2 < A ^ 2 := by linarith [hAB, hmul]
    have hBA_lt : B < A := (sq_lt_sq₀ (le_of_lt hB_pos) hA_nn).mp hpos
    have hRL_lt : R ^ 2 < L ^ 2 := by linarith [hLR, hBA_lt]
    have : R < L := (sq_lt_sq₀ (le_of_lt hR_pos') (le_of_lt hL_pos')).mp hRL_lt
    linarith [hD_eq']

/-- **Exact Infinite-Family Phase Transition Theorem**:
    For every `m : ℕ` and every `λ > -2`, `t1Fam m` and `tLamFam m` are both chemical trees
    in `T_{21 + 3*m, 14 + 2*m}` whose variable Euler–Sombor ordering reverses strictly and
    uniquely at `lambdaCrit = (-459 + 24√14) / 188 ∈ (-197/100, -196/100)`. -/
theorem vareus_fam_exact_phase_transition (m : ℕ) (lam : ℝ) (hl : -2 < lam) :
    (lam < lambdaCrit → varEUSIndex (t1Fam m) lam < varEUSIndex (tLamFam m) lam) ∧
    (lam = lambdaCrit → varEUSIndex (t1Fam m) lam = varEUSIndex (tLamFam m) lam) ∧
    (lambdaCrit < lam → varEUSIndex (tLamFam m) lam < varEUSIndex (t1Fam m) lam) := by
  have hd := varEUSIndex_fam_diff m lam
  have hs := dflip_sign lam hl
  refine ⟨fun h => by linarith [hs.1 h], fun h => by linarith [hs.2.1 h],
          fun h => by linarith [hs.2.2 h]⟩

/-- At `λ = 1`, `t1Fam m` strictly beats `tLamFam m` for every `m : ℕ`. -/
theorem vareus_fam_at_one (m : ℕ) :
    varEUSIndex (tLamFam m) 1 < varEUSIndex (t1Fam m) 1 := by
  have hb := lambdaCrit_bounds
  exact (vareus_fam_exact_phase_transition m 1 (by norm_num)).2.2 (by linarith)

/-- At `λ = -199/100`, `tLamFam m` strictly beats `t1Fam m` for every `m : ℕ`. -/
theorem vareus_fam_at_neg_199_100 (m : ℕ) :
    varEUSIndex (t1Fam m) (-199 / 100) < varEUSIndex (tLamFam m) (-199 / 100) := by
  have hb := lambdaCrit_bounds
  exact (vareus_fam_exact_phase_transition m (-199 / 100) (by norm_num)).1 (by linarith)

/-- Bracket corollary for every `m : ℕ`:
    `T_lam^(m)` wins at `-197/100`, `T_1^(m)` at `-196/100`. -/
theorem vareus_fam_flip_bracket (m : ℕ) :
    varEUSIndex (t1Fam m) (-197 / 100) < varEUSIndex (tLamFam m) (-197 / 100) ∧
    varEUSIndex (tLamFam m) (-196 / 100) < varEUSIndex (t1Fam m) (-196 / 100) := by
  have hb := lambdaCrit_bounds
  exact ⟨(vareus_fam_exact_phase_transition m (-197 / 100) (by norm_num)).1 hb.1,
         (vareus_fam_exact_phase_transition m (-196 / 100) (by norm_num)).2.2 hb.2⟩

/-! ### Positive Half-Line Stability Theorems (`λ ∈ [0, 2)`) -/

/-- Strict convexity of `a ↦ f_λ(a, c)` for all `a, c ≥ 1` and `λ ∈ (-2, 2)`. -/
theorem eus_strict_convex (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (lam : ℝ)
    (hl1 : -2 < lam) (hl2 : lam < 2) :
    2 * eusEdgeWeight lam a c <
      eusEdgeWeight lam (a - 1) c + eusEdgeWeight lam (a + 1) c := by
  unfold eusEdgeWeight
  set ar : ℝ := (a : ℝ)
  set cr : ℝ := (c : ℝ)
  have hcast_sub : ((a - 1 : ℕ) : ℝ) = ar - 1 := by simp [ar, Nat.cast_sub ha]
  have hcast_add : ((a + 1 : ℕ) : ℝ) = ar + 1 := by simp [ar, Nat.cast_add]
  rw [hcast_sub, hcast_add]
  have hcr : 0 < cr := Nat.cast_pos.mpr hc
  have har : 1 ≤ ar := Nat.one_le_cast.mpr ha
  set pm := (ar - 1) ^ 2 + cr ^ 2 + lam * (ar - 1) * cr
  set p0 := ar ^ 2 + cr ^ 2 + lam * ar * cr
  set pp := (ar + 1) ^ 2 + cr ^ 2 + lam * (ar + 1) * cr
  have h2lam : 0 < 2 + lam := by linarith
  have ham1 : 0 ≤ ar - 1 := by linarith
  have hpm_nn : 0 ≤ pm := by
    have : pm = ((ar - 1) - cr) ^ 2 + (2 + lam) * (ar - 1) * cr := by ring
    rw [this]; positivity
  have hp0_nn : 0 ≤ p0 := by
    have : p0 = (ar - cr) ^ 2 + (2 + lam) * ar * cr := by ring
    rw [this]; positivity
  have hpp_nn : 0 ≤ pp := by
    have : pp = ((ar + 1) - cr) ^ 2 + (2 + lam) * (ar + 1) * cr := by ring
    rw [this]; positivity
  have hkey : (p0 - 1) ^ 2 < pm * pp := by
    have hid : pm * pp - (p0 - 1) ^ 2 = (4 - lam ^ 2) * cr ^ 2 := by ring
    have h4 : 0 < 4 - lam ^ 2 := by
      have : (2 - lam) * (2 + lam) = 4 - lam ^ 2 := by ring
      rw [← this]; exact mul_pos (by linarith) h2lam
    have hpos : 0 < (4 - lam ^ 2) * cr ^ 2 := mul_pos h4 (sq_pos_of_pos hcr)
    linarith
  have hprod_gt : p0 - 1 < Real.sqrt pm * Real.sqrt pp := by
    have hsq : (Real.sqrt pm * Real.sqrt pp) ^ 2 = pm * pp := by
      rw [mul_pow, Real.sq_sqrt hpm_nn, Real.sq_sqrt hpp_nn]
    have hnn : 0 ≤ Real.sqrt pm * Real.sqrt pp := by positivity
    nlinarith
  have hsum_sq : (2 * Real.sqrt p0) ^ 2 < (Real.sqrt pm + Real.sqrt pp) ^ 2 := by
    have h1 : pm + pp = 2 * p0 + 2 := by ring
    nlinarith [Real.sq_sqrt hpm_nn, Real.sq_sqrt hp0_nn, Real.sq_sqrt hpp_nn]
  nlinarith [Real.sqrt_nonneg p0, Real.sqrt_nonneg pm, Real.sqrt_nonneg pp]

/-- `f_λ(3, 4) < f_λ(4, 4)` for all `λ > -7/4` (sharp switching threshold is `λ = -7/4`). -/
theorem eus_f44_gt_f34 (lam : ℝ) (hl : -7 / 4 < lam) :
    eusEdgeWeight lam 3 4 < eusEdgeWeight lam 4 4 := by
  unfold eusEdgeWeight
  apply Real.sqrt_lt_sqrt
  · norm_num; linarith
  · norm_num; linarith

/-- `f_λ(3, 3) < f_λ(2, 4)` for all `λ ∈ (-2, 2)`. -/
theorem eus_f24_gt_f33 (lam : ℝ) (hl1 : -2 < lam) (hl2 : lam < 2) :
    eusEdgeWeight lam 3 3 < eusEdgeWeight lam 2 4 := by
  unfold eusEdgeWeight
  apply Real.sqrt_lt_sqrt
  · norm_num; linarith
  · norm_num; linarith

/-- Core Su transfer inequality `A_1(λ) > 0` for all `λ ∈ [0, 2)`:
    `3 (f_λ(4,4) - f_λ(3,4)) + (f_λ(2,4) - f_λ(3,3)) + (f_λ(1,2) - f_λ(1,3)) > 0`. -/
theorem eus_su_A1_pos (lam : ℝ) (hl0 : 0 ≤ lam) (hl2 : lam < 2) :
    0 < 3 * (eusEdgeWeight lam 4 4 - eusEdgeWeight lam 3 4) +
      (eusEdgeWeight lam 2 4 - eusEdgeWeight lam 3 3) +
      (eusEdgeWeight lam 1 2 - eusEdgeWeight lam 1 3) := by
  have h24_33 := eus_f24_gt_f33 lam (by linarith) hl2
  have h12 : eusEdgeWeight lam 1 2 = Real.sqrt (5 + 2 * lam) := by
    unfold eusEdgeWeight; congr 1; norm_num; ring
  have h13 : eusEdgeWeight lam 1 3 = Real.sqrt (10 + 3 * lam) := by
    unfold eusEdgeWeight; congr 1; norm_num; ring
  have h34 : eusEdgeWeight lam 3 4 = Real.sqrt (25 + 12 * lam) := by
    unfold eusEdgeWeight; congr 1; norm_num; ring
  have h44 : eusEdgeWeight lam 4 4 = Real.sqrt (32 + 16 * lam) := by
    unfold eusEdgeWeight; congr 1; norm_num; ring
  have h13_12 : eusEdgeWeight lam 1 3 - eusEdgeWeight lam 1 2 < 1 := by
    rw [h12, h13]
    set s12 : ℝ := Real.sqrt (5 + 2 * lam)
    set s13 : ℝ := Real.sqrt (10 + 3 * lam)
    have hs12_sq : s12 ^ 2 = 5 + 2 * lam := Real.sq_sqrt (by linarith)
    have hs13_sq : s13 ^ 2 = 10 + 3 * lam := Real.sq_sqrt (by linarith)
    have hs12_nn : 0 ≤ s12 := Real.sqrt_nonneg _
    have hs13_nn : 0 ≤ s13 := Real.sqrt_nonneg _
    have hmid : 4 + lam < 2 * s12 := by nlinarith
    have : s13 ^ 2 < (s12 + 1) ^ 2 := by nlinarith
    nlinarith
  have h44_34 : 1 < 3 * (eusEdgeWeight lam 4 4 - eusEdgeWeight lam 3 4) := by
    rw [h34, h44]
    set s34 : ℝ := Real.sqrt (25 + 12 * lam)
    set s44 : ℝ := Real.sqrt (32 + 16 * lam)
    have hs34_sq : s34 ^ 2 = 25 + 12 * lam := Real.sq_sqrt (by linarith)
    have hs44_sq : s44 ^ 2 = 32 + 16 * lam := Real.sq_sqrt (by linarith)
    have hs34_nn : 0 ≤ s34 := Real.sqrt_nonneg _
    have hs44_nn : 0 ≤ s44 := Real.sqrt_nonneg _
    have hmid : 6 * s34 < 62 + 36 * lam := by nlinarith
    have : (3 * s34 + 1) ^ 2 < (3 * s44) ^ 2 := by nlinarith
    nlinarith
  linarith

/-- Degree-transfer inequality `A_2(λ) > 0` for all `λ ∈ (-7/4, 2)`:
    `f_λ(1,3) + 5 f_λ(3,4) < f_λ(1,4) + 3 f_λ(4,4) + 2 f_λ(2,4)`. -/
theorem eus_su_A2_pos (lam : ℝ) (hl : -7 / 4 < lam) (hl2 : lam < 2) :
    eusEdgeWeight lam 1 3 + 5 * eusEdgeWeight lam 3 4 <
      eusEdgeWeight lam 1 4 + 3 * eusEdgeWeight lam 4 4 + 2 * eusEdgeWeight lam 2 4 := by
  have h1 : eusEdgeWeight lam 1 3 < eusEdgeWeight lam 1 4 := by
    unfold eusEdgeWeight
    apply Real.sqrt_lt_sqrt
    · norm_num; linarith
    · norm_num; linarith
  have h2 := eus_f44_gt_f34 lam hl
  have h3 := eus_strict_convex 3 4 (by omega) (by omega) lam (by linarith) hl2
  norm_num at h3
  linarith

/-- Positivity of the phase-transition difference on the non-negative half-line `λ ≥ 0`. -/
theorem eus_flip_pos_on_nonneg (lam : ℝ) (hl : 0 ≤ lam) :
    3 * eusEdgeWeight lam 3 4 < eusEdgeWeight lam 2 4 + 2 * eusEdgeWeight lam 4 4 := by
  have hb := lambdaCrit_bounds
  have := (dflip_sign lam (by linarith)).2.2 (by linarith)
  linarith

end VarEUSFlip

end
