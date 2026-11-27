/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Gisin

/-!
# Controls

A direct check of the definitions, not using `gisin`:

* `bell_chsh`: for the Bell vector `(|00⟩ + |11⟩)/√2`, Alice measuring `Z` and `X` and Bob
  measuring `(Z + X)/√2` and `(Z − X)/√2`, `chsh` evaluates to `2√2`, the Tsirelson value.

Instances of the theorems, showing both sides of `gisin` take both truth values and the hypotheses
can be met:

* `one_isObservable`: the identity is an observable, so the quantifiers range over a non-empty set.
* `ket00`: the basis vector `|00⟩` is a unit product vector, so it satisfies the CHSH inequality
  for every choice of observables (`ket00_abs_chsh_le`).
* `bell`: the Bell vector `(|00⟩ + |11⟩)/√2` is not a product, so it violates the inequality
  (`bell_violates`).
* `weak`: the weakly entangled two-qubit vector `c|00⟩ + s|11⟩` with `c = 9999/10001` and
  `s = 200/10001` (so `s/c ≈ 0.02`) still violates it (`weak_violates`).
* `diag3`: the `3 ⊗ 3` vector `(|00⟩ + |11⟩ + |22⟩)/√3` violates it; its third Schmidt term lies
  outside the two used for the violation, so the remainder in the proof is non-zero.

The axiom audit would catch a `sorry`: the canary comes last.
-/

@[expose] public section

open Matrix

namespace Gisin.Control

lemma one_isObservable {m : Type*} [Fintype m] [DecidableEq m] :
    IsObservable (1 : Matrix m m ℂ) :=
  ⟨isHermitian_one, Matrix.one_mul 1⟩

/-- A vector with `ψ(i, j) ψ(i', j') ≠ ψ(i, j') ψ(i', j)` is not a product. -/
lemma not_isProduct_of_minor {m n : Type*} {ψ : m × n → ℂ} {i i' : m} {j j' : n}
    (h : ψ (i, j) * ψ (i', j') ≠ ψ (i, j') * ψ (i', j)) : ¬ IsProduct ψ := by
  rintro ⟨a, b, hab⟩
  apply h
  rw [hab, hab, hab, hab]
  ring

/-! ### A product vector -/

/-- `|00⟩`. -/
def ket00 : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) then 1 else 0

lemma ket00_norm : ∑ x, ‖ket00 x‖ ^ 2 = 1 := by
  simp [ket00, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma ket00_isProduct : IsProduct ket00 :=
  ⟨fun i => if i = 0 then 1 else 0, fun j => if j = 0 then 1 else 0, by
    intro i j; fin_cases i <;> fin_cases j <;> simp [ket00]⟩

theorem ket00_abs_chsh_le {A₀ A₁ B₀ B₁ : Matrix (Fin 2) (Fin 2) ℂ} (hA₀ : IsObservable A₀)
    (hA₁ : IsObservable A₁) (hB₀ : IsObservable B₀) (hB₁ : IsObservable B₁) :
    |chsh ket00 A₀ A₁ B₀ B₁| ≤ 2 :=
  abs_chsh_le_of_isProduct ket00 ket00_norm ket00_isProduct hA₀ hA₁ hB₀ hB₁

/-! ### Diagonal vectors `Σᵢ cᵢ |ii⟩` -/

/-- `Σᵢ c i |ii⟩`. -/
noncomputable def diagVec {k : ℕ} (c : Fin k → ℝ) : Fin k × Fin k → ℂ :=
  fun p => if p.1 = p.2 then (c p.1 : ℂ) else 0

lemma diagVec_norm {k : ℕ} (c : Fin k → ℝ) : ∑ x, ‖diagVec c x‖ ^ 2 = ∑ i, c i ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [diagVec]
  · intro j _ hj; simp [diagVec, Ne.symm hj]
  · simp

lemma diagVec_not_isProduct {k : ℕ} (c : Fin k → ℝ) {i i' : Fin k} (hii' : i ≠ i')
    (hi : c i ≠ 0) (hi' : c i' ≠ 0) : ¬ IsProduct (diagVec c) := by
  refine not_isProduct_of_minor (i := i) (i' := i') (j := i) (j' := i') ?_
  simp [diagVec, hii', Ne.symm hii', hi, hi']

/-! ### The Bell vector -/

/-- `(|00⟩ + |11⟩)/√2`. -/
noncomputable def bell : Fin 2 × Fin 2 → ℂ := diagVec fun _ => (Real.sqrt 2)⁻¹

lemma bell_norm : ∑ x, ‖bell x‖ ^ 2 = 1 := by
  rw [bell, diagVec_norm, Fin.sum_univ_two, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem bell_violates : ∃ A₀ A₁ B₀ B₁, IsObservable A₀ ∧ IsObservable A₁ ∧ IsObservable B₀ ∧
    IsObservable B₁ ∧ 2 < chsh bell A₀ A₁ B₀ B₁ :=
  (gisin bell bell_norm).1
    (diagVec_not_isProduct _ (i := 0) (i' := 1) (by decide) (by positivity) (by positivity))

/-- **A direct evaluation of the definitions**, not through `gisin`: the Bell vector with Alice's
`Z`, `X` and Bob's `(Z + X)/√2`, `(Z − X)/√2` has CHSH value `2√2`. -/
theorem bell_chsh :
    chsh bell (rot 1 0) (rot 0 1) (rot (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹)
      (rot (Real.sqrt 2)⁻¹ (-(Real.sqrt 2)⁻¹)) = 2 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  simp only [chsh, corr, bell, diagVec, rot, dotProduct, mulVec, kronecker, kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply]
  simp
  field_simp
  nlinarith [h2]

/-! ### A weakly entangled two-qubit vector -/

/-- `c|00⟩ + s|11⟩` with `c = 9999/10001`, `s = 200/10001`. -/
noncomputable def weak : Fin 2 × Fin 2 → ℂ := diagVec ![9999 / 10001, 200 / 10001]

lemma weak_norm : ∑ x, ‖weak x‖ ^ 2 = 1 := by
  rw [weak, diagVec_norm, Fin.sum_univ_two]
  norm_num

theorem weak_violates : ∃ A₀ A₁ B₀ B₁, IsObservable A₀ ∧ IsObservable A₁ ∧ IsObservable B₀ ∧
    IsObservable B₁ ∧ 2 < chsh weak A₀ A₁ B₀ B₁ :=
  (gisin weak weak_norm).1
    (diagVec_not_isProduct _ (i := 0) (i' := 1) (by decide) (by norm_num) (by norm_num))

/-! ### A `3 ⊗ 3` vector with three Schmidt terms -/

/-- `(|00⟩ + |11⟩ + |22⟩)/√3`. -/
noncomputable def diag3 : Fin 3 × Fin 3 → ℂ := diagVec fun _ => (Real.sqrt 3)⁻¹

lemma diag3_norm : ∑ x, ‖diag3 x‖ ^ 2 = 1 := by
  rw [diag3, diagVec_norm, Fin.sum_univ_three, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem diag3_violates : ∃ A₀ A₁ B₀ B₁, IsObservable A₀ ∧ IsObservable A₁ ∧ IsObservable B₀ ∧
    IsObservable B₁ ∧ 2 < chsh diag3 A₀ A₁ B₀ B₁ :=
  (gisin diag3 diag3_norm).1
    (diagVec_not_isProduct _ (i := 0) (i' := 1) (by decide) (by positivity) (by positivity))

/-! ### Axioms -/

/--
info: 'Gisin.Control.ket00_abs_chsh_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Gisin.Control.ket00_abs_chsh_le

/--
info: 'Gisin.Control.bell_violates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Gisin.Control.bell_violates

/--
info: 'Gisin.Control.bell_chsh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Gisin.Control.bell_chsh

/--
info: 'Gisin.Control.weak_violates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Gisin.Control.weak_violates

/--
info: 'Gisin.Control.diag3_violates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Gisin.Control.diag3_violates

end Gisin.Control

/-! ### The canary, last -/

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem canary : False := sorry

/-- info: 'canary' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms canary
