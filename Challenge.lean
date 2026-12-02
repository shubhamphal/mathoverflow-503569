module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.GroupTheory.Index

@[expose] public section

/-!
# Challenge Statement — Finite-Index Subgroups of Transcendental Galois Groups (MathOverflow 503569)

MathOverflow question 503569 (asked November 2025) asks whether, for a transcendental extension
`K / k` of algebraically closed fields (with primary interest in positive characteristic), the
abstract automorphism group `G = Aut(K / k) = (K ≃ₐ[k] K)` can have any proper subgroup of finite
index.

We resolve this affirmatively across all universe levels `u, v`, and prove more generally that for
every prime `p`, every field `k` of characteristic `p`, and `K = AlgebraicClosure (RatFunc k)`,
there exists a surjective group homomorphism `(K ≃ₐ[k] K) →* Multiplicative ℤ` and consequently a
normal subgroup of `K ≃ₐ[k] K` of exact finite index `n` for every `n ≥ 1` (proper for all `n ≥ 2`).
-/

universe u v

namespace Mathoverflow503569

/-- Abbreviation for the algebraic closure `K` of the rational function field `RatFunc k`. -/
abbrev TransClosure (k : Type u) [Field k] : Type u := AlgebraicClosure (RatFunc k)

/-- For every field `k` of prime characteristic `p` and `K = AlgebraicClosure (RatFunc k)`, the
automorphism group `K ≃ₐ[k] K` admits a surjective group homomorphism onto `Multiplicative ℤ`. -/
theorem exists_surjective_hom_to_int (p : ℕ) [hp : Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] :
    ∃ ν : (TransClosure k ≃ₐ[k] TransClosure k) →* Multiplicative ℤ,
      Function.Surjective ν := by
  sorry

/-- For every field `k` of prime characteristic `p`, `K = AlgebraicClosure (RatFunc k)`, and every
integer `n ≥ 1`, `K ≃ₐ[k] K` admits a normal finite-index subgroup of exact index `n`. -/
theorem exists_normal_subgroup_of_index (p : ℕ) [hp : Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] (n : ℕ) (hn : 1 ≤ n) :
    ∃ H : Subgroup (TransClosure k ≃ₐ[k] TransClosure k),
      H.Normal ∧ H.FiniteIndex ∧ H.index = n := by
  sorry

/-- Whenever `n ≥ 2`, `K ≃ₐ[k] K` has a proper normal subgroup of exact finite index `n`. -/
theorem exists_proper_finiteIndex_normal_subgroup (p : ℕ) [hp : Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] (n : ℕ) (hn : 2 ≤ n) :
    ∃ H : Subgroup (TransClosure k ≃ₐ[k] TransClosure k),
      H.Normal ∧ H.FiniteIndex ∧ H.index = n ∧ H ≠ ⊤ := by
  sorry

/-- Universe-polymorphic resolution of MathOverflow 503569: it is not true that every transcendental
extension `K / k` of algebraically closed fields has no proper finite-index subgroup in
`K ≃ₐ[k] K`. -/
theorem mathoverflow_503569 :
    ¬ (∀ (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
        [IsAlgClosed k] [IsAlgClosed K], ¬ Algebra.IsAlgebraic k K →
        ∀ H : Subgroup (K ≃ₐ[k] K), H.FiniteIndex → H = ⊤) := by
  sorry

end Mathoverflow503569
