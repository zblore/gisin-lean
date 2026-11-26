/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Basic

/-!
# Gisin's theorem

N. Gisin, "Bell's inequality holds for all non-product states", *Phys. Lett. A* 154, 201-202
(1991); stated in N. Brunner, D. Cavalcanti, S. Pironio, V. Scarani and S. Wehner, "Bell
nonlocality", *Rev. Mod. Phys.* 86, 419 (2014), Section III.A: a pure state of two systems, of
any Hilbert space dimension, violates the CHSH inequality for some local measurements if and only
if it is not a product state.

Here the two systems are finite-dimensional, with orthonormal bases indexed by finite types `m`
and `n`, and a vector of the joint system is a function `ψ : m × n → ℂ`. The definitions are
those of `Gisin/Defs.lean`, verbatim.

* `IsObservable A`: `A` is a Hermitian involution, a `±1`-valued projective measurement.
* `corr ψ A B = ⟨ψ, (A ⊗ B) ψ⟩`, the correlation of `A` on the first system and `B` on the second.
* `chsh ψ A₀ A₁ B₀ B₁ = Re(⟨A₀B₀⟩ + ⟨A₀B₁⟩ + ⟨A₁B₀⟩ - ⟨A₁B₁⟩)` (Brunner et al., eq. (4)).
* `IsProduct ψ`: `ψ(i, j) = a(i) b(j)` for some `a`, `b`.

The theorems:

* `abs_chsh_le_of_isProduct`: a unit product vector satisfies the CHSH inequality, `|S| ≤ 2`;
* `gisin`: a unit vector violates it for some observables if and only if it is not a product.
-/

@[expose] public section

open Matrix

namespace Gisin

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A `±1`-valued observable: a Hermitian involution. These are the operators `2P - 1` for an
orthogonal projection `P`, i.e. two-outcome projective measurements with outcomes `±1`. -/
def IsObservable [DecidableEq m] (A : Matrix m m ℂ) : Prop :=
  A.IsHermitian ∧ A * A = 1

/-- The correlation `⟨ψ, (A ⊗ B) ψ⟩` of an observable `A` of the first system and an observable `B`
of the second. -/
noncomputable def corr (ψ : m × n → ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) : ℂ :=
  star ψ ⬝ᵥ (Matrix.kronecker A B *ᵥ ψ)

/-- The CHSH expression `⟨A₀B₀⟩ + ⟨A₀B₁⟩ + ⟨A₁B₀⟩ - ⟨A₁B₁⟩` (Brunner et al., *Rev. Mod. Phys.*
86, 419 (2014), eq. (4)), as a real number. -/
noncomputable def chsh (ψ : m × n → ℂ) (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ) : ℝ :=
  (corr ψ A₀ B₀ + corr ψ A₀ B₁ + corr ψ A₁ B₀ - corr ψ A₁ B₁).re

/-- `ψ` is a product vector `a ⊗ b`. -/
def IsProduct (ψ : m × n → ℂ) : Prop :=
  ∃ (a : m → ℂ) (b : n → ℂ), ∀ i j, ψ (i, j) = a i * b j

variable [DecidableEq m] [DecidableEq n]

/-- **The CHSH inequality for product vectors.** -/
theorem abs_chsh_le_of_isProduct (ψ : m × n → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (hp : IsProduct ψ)
    {A₀ A₁ : Matrix m m ℂ} {B₀ B₁ : Matrix n n ℂ} (hA₀ : IsObservable A₀)
    (hA₁ : IsObservable A₁) (hB₀ : IsObservable B₀) (hB₁ : IsObservable B₁) :
    |chsh ψ A₀ A₁ B₀ B₁| ≤ 2 := by
  sorry

/-- **Gisin's theorem.** A unit vector of two finite-dimensional systems violates the CHSH
inequality, for some choice of `±1`-valued observables, if and only if it is not a product
vector. -/
theorem gisin (ψ : m × n → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ¬ IsProduct ψ ↔ ∃ A₀ A₁ B₀ B₁, IsObservable A₀ ∧ IsObservable A₁ ∧ IsObservable B₀ ∧
      IsObservable B₁ ∧ 2 < chsh ψ A₀ A₁ B₀ B₁ := by
  sorry

end Gisin
