# Gisin's theorem for two finite-dimensional systems, in Lean

**Theorem** (N. Gisin, "Bell's inequality holds for all non-product states", *Phys. Lett. A* 154 (1991) 201–202; as stated in N. Brunner, D. Cavalcanti, S. Pironio, V. Scarani and S. Wehner, "Bell nonlocality", *Rev. Mod. Phys.* 86 (2014) 419, Section III.A). A pure state of two systems violates the CHSH inequality, for some choice of local measurements, if and only if it is not a product state.

Entanglement is necessary for Bell nonlocality, for any state. For mixed states it is not sufficient: Werner (1989) found entangled states whose correlations have a local model. For pure states it is: every entangled pure state, of any dimensions, violates the simplest Bell inequality. Popescu and Rohrlich (1992) extended pure-state Bell nonlocality to any number of systems, using Bell inequalities for many parties.

This repository proves it in Lean 4 with Mathlib, for two finite-dimensional systems of any dimensions.

## The statements

The two systems have orthonormal bases indexed by finite types `m` and `n`, and a vector of the joint system is a function `ψ : m × n → ℂ` on the product basis.

- An **observable** is a Hermitian involution, `Aᴴ = A` and `A A = 1` (`IsObservable`). These are the two-outcome projective measurements with outcomes ±1, `A = 2P − 1` for a projection `P`.
- The **correlation** of `A` on the first system and `B` on the second is `⟨ψ, (A ⊗ B) ψ⟩` (`corr`), with Mathlib's Kronecker product.
- The **CHSH expression** is `⟨A₀B₀⟩ + ⟨A₀B₁⟩ + ⟨A₁B₀⟩ − ⟨A₁B₁⟩` (`chsh`), Brunner et al.'s eq. (4), taken as a real number. For observables each correlation is real (`corr_im`), so nothing is lost.
- `ψ` is a **product** if `ψ(i, j) = a(i) b(j)` for some `a`, `b` (`IsProduct`).

```lean
theorem Gisin.abs_chsh_le_of_isProduct (ψ : m × n → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (hp : IsProduct ψ) {A₀ A₁ : Matrix m m ℂ} {B₀ B₁ : Matrix n n ℂ}
    (hA₀ : IsObservable A₀) (hA₁ : IsObservable A₁) (hB₀ : IsObservable B₀)
    (hB₁ : IsObservable B₁) :
    |chsh ψ A₀ A₁ B₀ B₁| ≤ 2

theorem Gisin.gisin (ψ : m × n → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ¬ IsProduct ψ ↔ ∃ A₀ A₁ B₀ B₁, IsObservable A₀ ∧ IsObservable A₁ ∧ IsObservable B₀ ∧
      IsObservable B₁ ∧ 2 < chsh ψ A₀ A₁ B₀ B₁
```

## The proof

1. **Product states** (`Gisin/Basic.lean`). For a product vector the correlation factorises, `⟨A ⊗ B⟩ = ⟨a, A a⟩⟨b, B b⟩`. For an observable, `⟨v, A v⟩` is real and at most `‖v‖²` in absolute value, because `‖(1 ± A) v‖² = 2(‖v‖² ± ⟨v, A v⟩)`. Then `|x₀(y₀ + y₁) + x₁(y₀ − y₁)| ≤ 2` for numbers in `[−1, 1]`.
2. **Two Schmidt terms** (`Gisin/Schmidt.lean`). Let `Ψ` be the coefficient matrix. If `Ψ Ψᴴ` has at most one non-zero eigenvalue, then ψ is a product: an eigenvector `e` with eigenvalue 0 has `eᴴ Ψ = 0`, so the eigenvector expansion `Ψ = Σₖ eₖ (eₖᴴ Ψ)` has at most one non-zero term. Otherwise take orthonormal eigenvectors `u₀, u₁` with eigenvalues `σ₀², σ₁² > 0`. Then `Ψ = U D Vᵀ + R`, where `D = diag(σ₀, σ₁)`, `V̄ = Ψᴴ U D⁻¹` has orthonormal columns, and the remainder `R = Ψ − U Uᴴ Ψ` satisfies `Uᴴ R = 0` and `R V̄ = 0`. No full singular value decomposition is needed.
3. **Embedded observables** (`Gisin/Embed.lean`). For a `2 × 2` Hermitian involution `W`, `1 + U (W − 1) Uᴴ` is an observable that acts as `W` on the span of `u₀, u₁` and as the identity on its orthogonal complement. On `Ψ = U D Vᵀ + R` the correlation of two such observables is `tr(D W D W′ᵀ) + ‖R‖²`: both operators fix `R`, and the cross terms vanish.
4. **The violation** (`Gisin/Main.lean`). Put `N = σ₀² + σ₁²`, `C = 2σ₀σ₁ > 0`, `r = √(N² + C²)`, `c = N/r`, `t = C/r`. Alice measures `Z` and `X`, Bob measures `cZ + tX` and `cZ − tX`, all embedded as above. The remainder contributes `2‖R‖² = 2(1 − N)` and the two Schmidt terms `2(cN + tC) = 2r`, so the CHSH value is `2 + 2(r − N) > 2`.

## Checks

- **Axioms.** `audit/Axioms.lean` uses `#guard_msgs` to require that both theorems, and the two halves of the argument, use only `propext`, `Classical.choice` and `Quot.sound`.
- **Controls.** `audit/Control.lean`:
  - a direct evaluation of the definitions, not through the theorem: the Bell state with Alice's `Z`, `X` and Bob's `(Z ± X)/√2` has `chsh` equal to `2√2` (`bell_chsh`);
  - the identity is an observable, so the quantifiers are not over an empty set;
  - `|00⟩` is a unit product vector, so it satisfies the bound for all observables;
  - the Bell state `(|00⟩ + |11⟩)/√2` violates it;
  - the weakly entangled `c|00⟩ + s|11⟩`, `c = 9999/10001`, `s = 200/10001`, violates it;
  - `(|00⟩ + |11⟩ + |22⟩)/√3` violates it. Its third Schmidt term lies outside the two the proof uses, so the remainder `R` is non-zero.

  The last four are instances of the theorems: they show the hypotheses can be met and both sides of `gisin` take both truth values.

  A canary at the end confirms that the axiom audit catches `sorry`.
- **CI** rebuilds the library and `Solution` with warnings as errors, runs both audits, checks `formalization.yaml`, and runs `lake comparator`.
- **Comparator.** `scripts/verify-comparator.sh` runs `lake comparator` in CI, sandboxed on Linux. It checks `Challenge.lean` against the proof and replays the proof through Lean's kernel, nanoda and con-ron.
  - I have run it locally on Windows, unsandboxed (`--inadvisably-no-sandbox`, with full paths to the nanoda and con-ron binaries in a copy of `comparator.json`), on 26 November 2026, and again after the review fixes on 27 November 2026.
  - It ended "Your solution is okay!", with con-ron (33,569 declarations), nanoda and Lean's kernel all accepting the proof.
  - An unsandboxed run is not the trusted check. Palomar's own sandboxed run is authoritative; CI repeats it as an extra check.

## Scope

Covered: two systems, any finite dimensions, unit vectors, ±1-valued projective observables, both directions.

Not covered: infinite-dimensional Hilbert spaces; general (POVM) measurements in the product bound; mixed states (the Horodecki criterion); the n-party version of Popescu and Rohrlich; the largest violation for a given state.

## Related work

- **What is new here is the violation direction:** every non-product pure state violates CHSH, in any finite dimensions, together with the equivalence. The product bound, `abs_chsh_le_of_isProduct`, is already known formally, and is included because the equivalence needs it:
  - **stalex444/werner-window** (Palomar `PALOMAR-2026-09-01-000003`) proves that every separable density matrix has CHSH expectation at most 2, at any finite dimensions and Hermitian-involution settings (`EntangledBorn.separable_chsh_le_general`). Applied with Alice's observables negated, it gives `−S ≤ 2` too, so for a unit product vector it implies all of `|S| ≤ 2`. It also exhibits the Bell state at the Tsirelson value. It does not state that every non-product pure state violates the inequality.
  - **Isabelle/HOL**, in the Archive of Formal Proofs: M. Echenim, ["Quantum projective measurements and the CHSH inequality"](https://isa-afp.org/entries/Projective_Measurements.html) (2021), and M. Echenim, M. Mhalla and C. Mori, ["The CHSH inequality: Tsirelson's upper-bound and other results"](https://isa-afp.org/entries/TsirelsonBound.html) (2023), which proves the bound for separable density matrices, Tsirelson's bound, and the Bell state reaching it. Neither states Gisin's theorem.
- **Other CHSH entries on Palomar**, both by stalex444, are bounds on the CHSH operator rather than statements about states: `PALOMAR-2026-08-19-000007` (stalex444/pdt-lean: the Landau identity, Tsirelson's bound in norm form, and the classical constant under a commuting party) and `PALOMAR-2026-10-28-000030` (stalex444/tsirelson-contractions: the same bounds for contractions, by dilation).
- **My earlier two-qubit case**, in [`csd-lean4`](https://github.com/zblore/csd-lean4/blob/0b6012ce2c572ebc115675a3022fa3a90eb0beb7/CsdLean4/LF6/GisinTheorem.lean): for `c|00⟩ + s|11⟩` with real `c, s > 0`, explicit Pauli settings give `2√(1 + 4c²s²)`. Not imported here.
- **Mathlib** has `CHSH_inequality_of_comm` and `tsirelson_inequality` (`Mathlib/Algebra/Star/CHSH.lean`), abstract operator inequalities with no states. Not used.
- **No earlier formal proof of Gisin's theorem that I could find.** Searches on 26 and 27 November 2026, none of them proof that nothing else exists:
  - GitHub code search for "Gisin" in Lean, Coq and Isabelle files, and for "Popescu Rohrlich" in Lean. The Coq hits (Horsocrates/theory-of-systems-coq) concern Gisin's finitist programme and a two-qubit Tsirelson calculation, not this theorem;
  - the Palomar registry, for Gisin, Popescu, Rohrlich, "non-product" and CHSH;
  - the Isabelle Archive of Formal Proofs CHSH entries above;
  - Mathlib, Physlib, QICLean, Lean-QIT, Lean-QuantumInfo, atlas-lean and cslib-frontier.

## Files

- `Challenge.lean` states the two theorems, ending in `sorry`. It imports only Mathlib, and a plain `lake build` prints its two `sorry` warnings, as expected.
- `Gisin/Defs.lean`: the definitions, as in `Challenge.lean`.
- `Gisin/Basic.lean`, `Embed.lean`, `Schmidt.lean`: the proof.
- `Gisin/Main.lean`: the theorems as stated in `Challenge.lean`. `Solution.lean` re-exports them.

## Building

Lean `v4.35.0-rc3` and Mathlib `5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`.

```
lake exe cache get
lake build
lake env lean audit/Axioms.lean
lake env lean audit/Control.lean
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

## How it was made

I drafted the Lean with Claude Code.

## Licence

Apache 2.0.
