module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.Tower
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# MathOverflow 503569: Finite-Index Subgroups of Transcendental Galois Groups

Let `K / k` be a transcendental extension of algebraically closed fields and let
`G = Aut(K / k) = (K ≃ₐ[k] K)`. MathOverflow question 503569 asks whether `G` can have any proper
subgroup of finite index, with primary emphasis on positive characteristic.

We answer this question **affirmatively**: for every prime `p`, every field `k` of characteristic
`p` (in particular every algebraically closed field `k` of characteristic `p`), and
`K = AlgebraicClosure (RatFunc k)`, the group `K ≃ₐ[k] K`
admits a canonical **surjective** group homomorphism onto `ℤ` (the *relative inseparable-degree
index*), and therefore possesses proper **normal** subgroups of **every** finite index `n ≥ 2`.

### Proof outline

1. Given any finitely generated intermediate field `F₀` of `K / k` with `K / F₀` algebraic, every
   `σ ∈ K ≃ₐ[k] K` maps `F₀` to a finitely generated intermediate field `F_σ = F₀.map σ` with
   `K / F_σ` algebraic. For any intermediate field `M ≥ F₀ ⊔ F_σ` finitely generated over `k`,
   both `M / F₀` and `M / F_σ` are finite, so their `p`-adic inseparable-degree exponents are
   finite and their difference
   `ν(σ) = log_p [M : F₀]_i - log_p [M : F_σ]_i ∈ ℤ`
   is independent of `M` by tower multiplicativity of inseparable degree
   (`Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic`).
2. Evaluating on the triple join `M = F₀ ⊔ F_σ ⊔ F_{σ * τ}` and transporting `[M : F_σ]_i` and
   `[M : F_{σ * τ}]_i` by `σ⁻¹` yields `ν(σ * τ) = ν(σ) + ν(τ)`.
3. For `F = RatFunc k` and `K = AlgebraicClosure F`, the partial Frobenius
   `t ↦ t ^ p` induces a `k`-algebra isomorphism `F ≃ₐ[k] F₁` onto `F₁ = k(t ^ p) ≤ F` with
   `[F : F₁]_i = [F : F₁] = p`. Lifting this isomorphism via `IsAlgClosure` yields
   `σ₀ ∈ K ≃ₐ[k] K` with `ν(σ₀) = -1`, so `ν` surjects onto `ℤ` and `ker (ν mod n)` is a normal
   subgroup of index `n` for every `n ≥ 1` (proper for every `n ≥ 2`).
4. Instantiating at `p = 2`, `k = AlgebraicClosure (ZMod 2)`, `K = AlgebraicClosure (RatFunc k)`,
   `n = 2`, and lifting universes via `ULift` resolves `mathoverflow_503569.{u, v}` for all
   universe levels `u, v`. (The same construction extends to every finite positive transcendence
   degree `d ≥ 1` by adjoining `t_1, …, t_d` and applying partial Frobenius to `t_d` over
   `k(t_1, …, t_{d-1})`, yielding a surjection onto `ℤ` and normal subgroups of every finite index
   `n ≥ 1`, in sharp contrast to
   Lascar's simplicity phenomenon in characteristic zero and in uncountable/infinite transcendence
   degree; the infinite-transcendence-degree variant over `AlgebraicClosure (ZMod p)` noted in a
   follow-up comment on MathOverflow 503569 remains a distinct question.)
-/

@[expose] public section

open IntermediateField Polynomial

universe u v

namespace Mathoverflow503569

section RelativeInsepIndex

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- For intermediate fields `L ≤ M` of `K / k`, the inseparable degree `[M : L]_i` with respect to
the inclusion algebra structure `IntermediateField.inclusion h`. -/
noncomputable def interInsepDeg {L M : IntermediateField k K} (h : L ≤ M) : ℕ :=
  letI : Algebra L M := (IntermediateField.inclusion h).toAlgebra
  Field.finInsepDegree L M

/-- For a prime `p` and `L ≤ M`, the `p`-adic valuation `v_p([M : L]_i)`. -/
noncomputable def insepExp (p : ℕ) {L M : IntermediateField k K} (h : L ≤ M) : ℕ :=
  padicValNat p (interInsepDeg h)

@[simp]
lemma interInsepDeg_refl (L : IntermediateField k K) :
    interInsepDeg (le_refl L) = 1 := by
  let : Algebra L L := (IntermediateField.inclusion (le_refl L)).toAlgebra
  have h1 : (IntermediateField.inclusion (le_refl L)) = AlgHom.id k L := rfl
  exact Field.finInsepDegree_self L

@[simp]
lemma insepExp_refl (p : ℕ) (L : IntermediateField k K) :
    insepExp p (le_refl L) = 0 := by
  simp [insepExp]

/-- Tower multiplicativity of `interInsepDeg` along `L ≤ M ≤ N` when `M / L` is algebraic. -/
lemma interInsepDeg_mul {L M N : IntermediateField k K} (hLM : L ≤ M) (hMN : M ≤ N)
    (halg : Algebra.IsAlgebraic L K) :
    interInsepDeg hLM * interInsepDeg hMN = interInsepDeg (hLM.trans hMN) := by
  let : Algebra L M := (IntermediateField.inclusion hLM).toAlgebra
  let : Algebra M N := (IntermediateField.inclusion hMN).toAlgebra
  let : Algebra L N := (IntermediateField.inclusion (hLM.trans hMN)).toAlgebra
  have : IsScalarTower L M N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic L M := Algebra.IsAlgebraic.tower_bot L M K
  exact Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic L M N

/-- Positivity of `interInsepDeg h` when `M / L` is finite-dimensional. -/
lemma interInsepDeg_ne_zero {L M : IntermediateField k K} (h : L ≤ M)
    (hfin : let : Algebra L M := (IntermediateField.inclusion h).toAlgebra
      FiniteDimensional L M) :
    interInsepDeg h ≠ 0 := by
  let : Algebra L M := (IntermediateField.inclusion h).toAlgebra
  have : FiniteDimensional L M := hfin
  exact (Module.finrank_pos (R := separableClosure L M) (M := M)).ne'

/-- Additive tower law for `insepExp p` along `L ≤ M ≤ N` when `N / L` is finite. -/
lemma insepExp_add (p : ℕ) [Fact p.Prime] {L M N : IntermediateField k K}
    (hLM : L ≤ M) (hMN : M ≤ N) (halg : Algebra.IsAlgebraic L K)
    (hfinLM : let : Algebra L M := (IntermediateField.inclusion hLM).toAlgebra
      FiniteDimensional L M)
    (hfinMN : let : Algebra M N := (IntermediateField.inclusion hMN).toAlgebra
      FiniteDimensional M N) :
    insepExp p (hLM.trans hMN) = insepExp p hLM + insepExp p hMN := by
  unfold insepExp
  rw [← interInsepDeg_mul hLM hMN halg,
    padicValNat.mul (interInsepDeg_ne_zero hLM hfinLM) (interInsepDeg_ne_zero hMN hfinMN)]

/-- Invariance of `interInsepDeg` under a `k`-algebra automorphism `σ : K ≃ₐ[k] K`. -/
lemma interInsepDeg_map (σ : K ≃ₐ[k] K) {L M : IntermediateField k K} (h : L ≤ M) :
    interInsepDeg (IntermediateField.map_mono σ.toAlgHom h) = interInsepDeg h := by
  let alg1 : Algebra L M := (IntermediateField.inclusion h).toAlgebra
  let L' : IntermediateField k K := L.map σ.toAlgHom
  let M' : IntermediateField k K := M.map σ.toAlgHom
  have h' : L' ≤ M' := IntermediateField.map_mono σ.toAlgHom h
  let alg2 : Algebra L' M' := (IntermediateField.inclusion h').toAlgebra
  let eL : L ≃+* L' := (IntermediateField.equivMap L σ.toAlgHom).toRingEquiv
  let eM : M ≃+* M' := (IntermediateField.equivMap M σ.toAlgHom).toRingEquiv
  let alg3 : Algebra L M' := RingHom.toAlgebra ((algebraMap L' M').comp eL.toRingHom)
  let eLM' : M ≃ₐ[L] M' :=
    { eM with
      commutes' := fun x => by
        ext
        rfl }
  have heq1 : @Field.finInsepDegree L M _ _ alg1 = @Field.finInsepDegree L M' _ _ alg3 :=
    Field.finInsepDegree_eq_of_equiv L M M' eLM'
  have heq2 : @Field.finInsepDegree L M' _ _ alg3 = @Field.finInsepDegree L' M' _ _ alg2 := by
    let : Algebra L L' := eL.toRingHom.toAlgebra
    have : IsScalarTower L L' M' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.IsAlgebraic L L' := by
      refine ⟨fun y => ?_⟩
      obtain ⟨x, rfl⟩ := eL.surjective y
      exact ⟨X - C x, X_sub_C_ne_zero x, by
        simp only [map_sub, aeval_X, aeval_C]
        exact sub_eq_zero.mpr rfl⟩
    have hmul := Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic L L' M'
    have hone : Field.finInsepDegree L L' = 1 := by
      have eLL' : L ≃ₐ[L] L' := { eL with commutes' := fun _ => rfl }
      rw [← Field.finInsepDegree_eq_of_equiv L L L' eLL', Field.finInsepDegree_self]
    simpa [hone] using hmul.symm
  exact (heq1.trans heq2).symm

lemma insepExp_map (p : ℕ) (σ : K ≃ₐ[k] K) {L M : IntermediateField k K} (h : L ≤ M) :
    insepExp p (IntermediateField.map_mono σ.toAlgHom h) = insepExp p h := by
  dsimp only [insepExp]
  rw [interInsepDeg_map]

/-- If `K` is algebraic over `L`, then `K` is algebraic over `L.map σ.toAlgHom`. -/
lemma isAlgebraic_map (σ : K ≃ₐ[k] K) (L : IntermediateField k K)
    (halg : Algebra.IsAlgebraic L K) :
    Algebra.IsAlgebraic (L.map σ.toAlgHom) K := by
  refine ⟨fun x => ?_⟩
  obtain ⟨P, hP0, hPx⟩ := halg.isAlgebraic (σ.symm x)
  let eL : L →+* L.map σ.toAlgHom := (IntermediateField.equivMap L σ.toAlgHom).toRingEquiv.toRingHom
  refine ⟨P.map eL, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (IntermediateField.equivMap L σ.toAlgHom).injective).mpr hP0
  · have hcomp : (algebraMap (L.map σ.toAlgHom) K).comp eL =
        σ.toRingHom.comp (algebraMap L K) := by
      ext
      rfl
    have hev : σ.toRingHom (Polynomial.aeval (σ.symm x) P) = 0 := by
      change σ (Polynomial.aeval (σ.symm x) P) = 0
      rw [hPx, map_zero]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at hev
    have happ : σ.toRingEquiv.toRingHom (σ.symm x) = x := σ.apply_symm_apply x
    rwa [happ] at hev

/-- If `M` is generated over `k` by a finite set `S` and `L ≤ M` satisfies `IsAlgebraic L K`,
then `M` is finite-dimensional over `L`. -/
lemma finiteDimensional_of_le_adjoin_finset {L M : IntermediateField k K} (h : L ≤ M)
    (halg : Algebra.IsAlgebraic L K) (S : Finset K)
    (hM : M = IntermediateField.adjoin k (S : Set K)) :
    let : Algebra L M := (IntermediateField.inclusion h).toAlgebra
    FiniteDimensional L M := by
  let : Algebra L M := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower L M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic L M := Algebra.IsAlgebraic.tower_bot L M K
  let T : Finset M := S.attach.map
    ⟨fun x => ⟨x.1, hM ▸ IntermediateField.subset_adjoin k (S : Set K) x.2⟩,
      fun a b hab => Subtype.ext (by simpa using congr_arg Subtype.val hab)⟩
  have htop : IntermediateField.adjoin L (T : Set M) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    have hsub : (S : Set K) ⊆
        Set.range (algebraMap (IntermediateField.adjoin L (T : Set M)) K) := by
      intro s hs
      have hsT :
          (⟨s, hM ▸ IntermediateField.subset_adjoin k (S : Set K) hs⟩ : M) ∈ (T : Set M) := by
        simp only [T, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and]
        exact ⟨⟨s, hs⟩, rfl⟩
      exact ⟨⟨⟨s, _⟩, IntermediateField.subset_adjoin L (T : Set M) hsT⟩, rfl⟩
    let E : IntermediateField k K :=
      { carrier := Set.range (fun z : IntermediateField.adjoin L (T : Set M) => z.1.1)
        add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩
        zero_mem' := ⟨0, rfl⟩
        mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩
        one_mem' := ⟨1, rfl⟩
        inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, rfl⟩
        algebraMap_mem' := fun c => ⟨algebraMap L _ (algebraMap k L c), rfl⟩ }
    have hME : M ≤ E := by
      rw [hM, IntermediateField.adjoin_le_iff]
      intro s hs
      obtain ⟨z, hz⟩ := hsub hs
      exact ⟨z, hz⟩
    obtain ⟨z, hz⟩ := hME hy
    have hzm : z.1 = ⟨y, hy⟩ := Subtype.ext hz
    exact hzm ▸ z.2
  have hfin_adj : FiniteDimensional L (IntermediateField.adjoin L (T : Set M)) :=
    IntermediateField.finiteDimensional_adjoin fun z _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := L) z).isIntegral
  have hfin_top : FiniteDimensional L (⊤ : IntermediateField L M) := htop ▸ hfin_adj
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

/-- A join of two finitely generated intermediate fields is finitely generated by the union of
their finite generating sets. -/
lemma adjoin_sup_adjoin [DecidableEq K] (S₁ S₂ : Finset K) :
    IntermediateField.adjoin k (S₁ : Set K) ⊔ IntermediateField.adjoin k (S₂ : Set K) =
      IntermediateField.adjoin k ((↑(S₁ ∪ S₂) : Set K)) := by
  rw [Finset.coe_union, IntermediateField.adjoin_union]

lemma map_adjoin_finset [DecidableEq K] (σ : K ≃ₐ[k] K) (S : Finset K) :
    (IntermediateField.adjoin k (S : Set K)).map σ.toAlgHom =
      IntermediateField.adjoin k ((↑(S.image σ) : Set K)) := by
  rw [Finset.coe_image, IntermediateField.adjoin_map]
  rfl

/-- Given a finite subset `S ⊆ K` such that `K` is algebraic over `F₀ = k(S)`, the *relative
inseparable-degree index* of `σ ∈ K ≃ₐ[k] K` is
`log_p [F₀ ⊔ σ(F₀) : F₀]_i - log_p [F₀ ⊔ σ(F₀) : σ(F₀)]_i ∈ ℤ`. -/
noncomputable def relInsepVal (p : ℕ) (S : Finset K) (σ : K ≃ₐ[k] K) : ℤ :=
  let F₀ := IntermediateField.adjoin k (S : Set K)
  let Fσ := F₀.map σ.toAlgHom
  (insepExp p (le_sup_left : F₀ ≤ F₀ ⊔ Fσ) : ℤ) -
    (insepExp p (le_sup_right : Fσ ≤ F₀ ⊔ Fσ) : ℤ)

/-- `relInsepVal p S σ` may be computed inside any finitely generated intermediate field
`M ≥ F₀ ⊔ σ(F₀)`. -/
lemma relInsepVal_eq_of_le (p : ℕ) [Fact p.Prime] (S : Finset K)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (S : Set K)) K)
    (σ : K ≃ₐ[k] K) {M : IntermediateField k K} (SM : Finset K)
    (hM : M = IntermediateField.adjoin k (SM : Set K))
    (hF₀ : IntermediateField.adjoin k (S : Set K) ≤ M)
    (hFσ : (IntermediateField.adjoin k (S : Set K)).map σ.toAlgHom ≤ M) :
    relInsepVal p S σ = (insepExp p hF₀ : ℤ) - (insepExp p hFσ : ℤ) := by
  classical
  let F₀ := IntermediateField.adjoin k (S : Set K)
  let Fσ := F₀.map σ.toAlgHom
  have hsup : F₀ ⊔ Fσ ≤ M := sup_le hF₀ hFσ
  have hsup_eq : F₀ ⊔ Fσ = IntermediateField.adjoin k ((↑(S ∪ S.image σ) : Set K)) := by
    dsimp only [F₀, Fσ]
    rw [map_adjoin_finset, adjoin_sup_adjoin]
  have halgσ : Algebra.IsAlgebraic Fσ K := isAlgebraic_map σ F₀ halg
  have halgsup : Algebra.IsAlgebraic ↥(F₀ ⊔ Fσ) K := by
    let : Algebra ↥F₀ ↥(F₀ ⊔ Fσ) :=
      (IntermediateField.inclusion (le_sup_left : F₀ ≤ F₀ ⊔ Fσ)).toAlgebra
    have : IsScalarTower ↥F₀ ↥(F₀ ⊔ Fσ) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Algebra.IsAlgebraic.tower_top (K := ↥F₀) (L := ↥(F₀ ⊔ Fσ)) (A := K)
  have h1 := insepExp_add p (le_sup_left : F₀ ≤ F₀ ⊔ Fσ) hsup halg
    (finiteDimensional_of_le_adjoin_finset le_sup_left halg _ hsup_eq)
    (finiteDimensional_of_le_adjoin_finset hsup halgsup SM hM)
  have h2 := insepExp_add p (le_sup_right : Fσ ≤ F₀ ⊔ Fσ) hsup halgσ
    (finiteDimensional_of_le_adjoin_finset le_sup_right halgσ _ hsup_eq)
    (finiteDimensional_of_le_adjoin_finset hsup halgsup SM hM)
  change (insepExp p (le_sup_left : F₀ ≤ F₀ ⊔ Fσ) : ℤ) -
      (insepExp p (le_sup_right : Fσ ≤ F₀ ⊔ Fσ) : ℤ) =
    (insepExp p hF₀ : ℤ) - (insepExp p hFσ : ℤ)
  omega

/-- The relative inseparable-degree index as a group homomorphism
`(K ≃ₐ[k] K) →* Multiplicative ℤ`. -/
noncomputable def relInsepHom (p : ℕ) [Fact p.Prime] (S : Finset K)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (S : Set K)) K) :
    (K ≃ₐ[k] K) →* Multiplicative ℤ where
  toFun σ := Multiplicative.ofAdd (relInsepVal p S σ)
  map_one' := by
    let F₀ := IntermediateField.adjoin k (S : Set K)
    have h1 : F₀.map (1 : K ≃ₐ[k] K).toAlgHom ≤ F₀ := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    have hval := relInsepVal_eq_of_le p S halg 1 S rfl (le_refl F₀) h1
    have heq : F₀.map (1 : K ≃ₐ[k] K).toAlgHom = F₀ :=
      le_antisymm h1 fun x hx => ⟨x, hx, rfl⟩
    have h0 : insepExp p h1 = 0 := by
      have : insepExp p h1 = insepExp p (le_refl F₀) := by congr!
      rw [this, insepExp_refl]
    rw [insepExp_refl, h0] at hval
    rw [← ofAdd_zero]
    exact congr_arg Multiplicative.ofAdd (by simpa using hval)
  map_mul' σ τ := by
    classical
    let F₀ := IntermediateField.adjoin k (S : Set K)
    let Fσ := F₀.map σ.toAlgHom
    let Fτ := F₀.map τ.toAlgHom
    let Fστ := F₀.map (σ * τ).toAlgHom
    let M := (F₀ ⊔ Fσ) ⊔ Fστ
    let SM : Finset K := (S ∪ S.image σ) ∪ S.image (σ * τ)
    have hM : M = IntermediateField.adjoin k (SM : Set K) := by
      dsimp only [M, SM, F₀, Fσ, Fστ]
      rw [map_adjoin_finset, map_adjoin_finset, adjoin_sup_adjoin, adjoin_sup_adjoin]
    have hF₀M : F₀ ≤ M := le_sup_left.trans le_sup_left
    have hFσM : Fσ ≤ M := le_sup_right.trans le_sup_left
    have hFστM : Fστ ≤ M := le_sup_right
    have h_mul := relInsepVal_eq_of_le p S halg (σ * τ) SM hM hF₀M hFστM
    have h_σ := relInsepVal_eq_of_le p S halg σ SM hM hF₀M hFσM
    let M' := M.map σ.symm.toAlgHom
    have hM' : M' = IntermediateField.adjoin k ((↑(SM.image σ.symm) : Set K)) := by
      dsimp only [M']
      rw [hM, map_adjoin_finset]
    have hF₀M' : F₀ ≤ M' := fun x hx =>
      ⟨σ x, hFσM ⟨x, hx, rfl⟩, σ.symm_apply_apply x⟩
    have hFτM' : Fτ ≤ M' := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨σ (τ x), hFστM ⟨x, hx, rfl⟩, σ.symm_apply_apply (τ x)⟩
    have h_τ := relInsepVal_eq_of_le p S halg τ (SM.image σ.symm) hM' hF₀M' hFτM'
    have htr1 : insepExp p hF₀M' = insepExp p hFσM := by
      rw [← insepExp_map p σ hF₀M']
      have heqM : M'.map σ.toAlgHom = M := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
        · intro hx; exact ⟨σ.symm x, ⟨x, hx, rfl⟩, σ.apply_symm_apply x⟩
      congr!
    have htr2 : insepExp p hFτM' = insepExp p hFστM := by
      rw [← insepExp_map p σ hFτM']
      have heqM : M'.map σ.toAlgHom = M := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
        · intro hx; exact ⟨σ.symm x, ⟨x, hx, rfl⟩, σ.apply_symm_apply x⟩
      have heqF : Fτ.map σ.toAlgHom = Fστ := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨τ y, ⟨y, hy, rfl⟩, rfl⟩
      congr!
    rw [← ofAdd_add]
    congr 1
    omega

end RelativeInsepIndex

section TranscendentalFrobenius

variable (p : ℕ) [hp : Fact p.Prime] (k : Type u) [Field k] [CharP k p]

/-- Abbreviation for the algebraic closure `K` of the rational function field `RatFunc k`. -/
abbrev TransClosure : Type u := AlgebraicClosure (RatFunc k)

/-- The canonical transcendental generator `t = X ∈ K = AlgebraicClosure (RatFunc k)`. -/
noncomputable def transGen : TransClosure k :=
  algebraMap (RatFunc k) (TransClosure k) RatFunc.X

/-- The extension `TransClosure k / k` is not algebraic, because `t = RatFunc.X` is transcendental
over `k`. -/
theorem not_isAlgebraic_transClosure : ¬ Algebra.IsAlgebraic k (TransClosure k) := by
  intro halg
  obtain ⟨P, hP0, hPt⟩ := halg.isAlgebraic (transGen k)
  apply hP0
  have hinj : Function.Injective (algebraMap (RatFunc k) (TransClosure k)) :=
    RingHom.injective _
  have hPX : Polynomial.aeval (RatFunc.X : RatFunc k) P = 0 := by
    apply hinj
    rw [map_zero]
    have hmap : (algebraMap (RatFunc k) (TransClosure k)) (Polynomial.aeval RatFunc.X P) =
        Polynomial.aeval (transGen k) P := by
      simpa [transGen] using
        (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k (RatFunc k) (TransClosure k))
          RatFunc.X P).symm
    rw [hmap, hPt]
  have hPeq : ∀ R : k[X],
      Polynomial.aeval (RatFunc.X : RatFunc k) R = algebraMap k[X] (RatFunc k) R := by
    intro R
    induction R using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X,
        map_mul, map_pow, RatFunc.algebraMap_C]
      rfl
  exact (IsFractionRing.injective k[X] (RatFunc k)) (by rw [← hPeq P, hPX, map_zero])

/-- The intermediate field `k(t) ⊆ TransClosure k` coincides with the image of `RatFunc k`. -/
lemma adjoin_transGen_eq_range :
    IntermediateField.adjoin k ({transGen k} : Set (TransClosure k)) =
      (IsScalarTower.toAlgHom k (RatFunc k) (TransClosure k)).fieldRange := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨RatFunc.X, rfl⟩
  · rintro _ ⟨f, rfl⟩
    induction f using RatFunc.induction_on' with
    | _pq P Q hQ =>
      let F₀ := IntermediateField.adjoin k ({transGen k} : Set (TransClosure k))
      have hpoly : ∀ R : k[X],
          algebraMap (RatFunc k) (TransClosure k) (algebraMap k[X] (RatFunc k) R) ∈ F₀ := by
        intro R
        induction R using Polynomial.induction_on' with
        | add a b ha hb =>
          rw [map_add, map_add]
          exact F₀.add_mem ha hb
        | monomial n c =>
          have hmon : algebraMap k[X] (RatFunc k) (Polynomial.monomial n c) =
              algebraMap k (RatFunc k) c * RatFunc.X ^ n := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C]
            rfl
          rw [hmon, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
          exact F₀.mul_mem (F₀.algebraMap_mem c)
            (pow_mem (IntermediateField.subset_adjoin k _ (Set.mem_singleton _)) n)
      have hdiv : (algebraMap k[X] (RatFunc k) P) / (algebraMap k[X] (RatFunc k) Q) =
          RatFunc.mk P Q := by
        rw [RatFunc.mk_eq_div]
      rw [← hdiv, map_div₀]
      exact F₀.div_mem (hpoly P) (hpoly Q)

/-- `TransClosure k` is algebraic over `k(t)`. -/
lemma isAlgebraic_adjoin_transGen :
    Algebra.IsAlgebraic
      (IntermediateField.adjoin k ({transGen k} : Set (TransClosure k))) (TransClosure k) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨P, hP0, hPx⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc k) x)
  let F₀ := IntermediateField.adjoin k ({transGen k} : Set (TransClosure k))
  let ι : RatFunc k →+* F₀ :=
    { toFun := fun f => ⟨algebraMap (RatFunc k) (TransClosure k) f,
        by
          have hmem : algebraMap (RatFunc k) (TransClosure k) f ∈
              (IsScalarTower.toAlgHom k (RatFunc k) (TransClosure k)).fieldRange := ⟨f, rfl⟩
          rwa [← adjoin_transGen_eq_range k] at hmem⟩
      map_one' := by ext; exact map_one _
      map_mul' := fun a b => by ext; exact map_mul _ a b
      map_zero' := by ext; exact map_zero _
      map_add' := fun a b => by ext; exact map_add _ a b }
  have hinj : Function.Injective ι := fun _ _ hab =>
    RingHom.injective (algebraMap (RatFunc k) (TransClosure k)) (Subtype.ext_iff.mp hab)
  refine ⟨P.map ι, (Polynomial.map_ne_zero_iff hinj).mpr hP0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hPx

/-- The partial Frobenius `k`-algebra endomorphism `φ : RatFunc k →ₐ[k] RatFunc k` sending
`X ↦ X ^ p`. -/
noncomputable def ratFuncPartFrob : RatFunc k →ₐ[k] RatFunc k :=
  RatFunc.liftAlgHom
    (Algebra.ofId k[X] (RatFunc k) |>.restrictScalars k |>.comp
      (Polynomial.aeval (X ^ p : k[X])))
    (by
      intro Q hQ
      rw [mem_nonZeroDivisors_iff_ne_zero] at hQ
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
        Algebra.ofId_apply]
      intro h0
      have hQp : Q.comp (X ^ p) = 0 := by
        have h1 : Polynomial.aeval (X ^ p : k[X]) Q = 0 :=
          IsFractionRing.injective k[X] (RatFunc k) (h0.trans (map_zero _).symm)
        rw [Polynomial.aeval_def, Polynomial.algebraMap_eq] at h1
        exact h1
      have hdeg := congr_arg Polynomial.natDegree hQp
      by_cases hc : Q.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hc] at hQp hQ
        simp only [Polynomial.C_comp] at hQp
        exact hQ hQp
      · rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow,
          Polynomial.natDegree_zero] at hdeg
        exact mul_ne_zero hc hp.out.ne_zero hdeg)

omit [CharP k p] in
lemma ratFuncPartFrob_algebraMap_poly (P : k[X]) :
    ratFuncPartFrob p k (algebraMap k[X] (RatFunc k) P) =
      algebraMap k[X] (RatFunc k) (P.comp (X ^ p)) := by
  have h1 : ratFuncPartFrob p k (algebraMap k[X] (RatFunc k) P) /
      ratFuncPartFrob p k (algebraMap k[X] (RatFunc k) 1) = _ :=
    RatFunc.liftAlgHom_apply_div' _ _ P 1
  simp only [map_one, div_one, AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
    Algebra.ofId_apply] at h1
  rw [h1]
  rfl

omit [CharP k p] in
lemma ratFuncPartFrob_X :
    ratFuncPartFrob p k RatFunc.X = RatFunc.X ^ p := by
  have hX : (RatFunc.X : RatFunc k) = algebraMap k[X] (RatFunc k) X := rfl
  rw [hX, ratFuncPartFrob_algebraMap_poly, Polynomial.X_comp, map_pow]

omit [CharP k p] in
/-- `RatFunc.X` does not lie in the image `k(X ^ p)` of `ratFuncPartFrob p k`. -/
lemma X_notMem_partFrob_fieldRange :
    (RatFunc.X : RatFunc k) ∉ (ratFuncPartFrob p k).fieldRange := by
  rintro ⟨f, hf⟩
  induction f using RatFunc.induction_on' with
  | _pq P Q hQ =>
    have hdiv : RatFunc.mk P Q =
        algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q := by
      rw [RatFunc.mk_eq_div]
    rw [hdiv, map_div₀] at hf
    change ratFuncPartFrob p k (algebraMap k[X] (RatFunc k) P) /
        ratFuncPartFrob p k (algebraMap k[X] (RatFunc k) Q) = RatFunc.X at hf
    rw [ratFuncPartFrob_algebraMap_poly, ratFuncPartFrob_algebraMap_poly] at hf
    have hQ0 : algebraMap k[X] (RatFunc k) (Q.comp (X ^ p)) ≠ 0 := by
      intro h0
      have hQc : Q.comp (X ^ p) = 0 :=
        IsFractionRing.injective k[X] (RatFunc k) (h0.trans (map_zero _).symm)
      by_cases hc : Q.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hc] at hQc hQ
        simp only [Polynomial.C_comp] at hQc
        exact hQ hQc
      · have hdeg := congr_arg Polynomial.natDegree hQc
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow,
          Polynomial.natDegree_zero] at hdeg
        exact mul_ne_zero hc hp.out.ne_zero hdeg
    have hmul : algebraMap k[X] (RatFunc k) (P.comp (X ^ p)) =
        algebraMap k[X] (RatFunc k) (X * Q.comp (X ^ p)) := by
      rw [map_mul]
      exact (div_eq_iff hQ0).mp hf
    have hpoly : P.comp (X ^ p) = X * Q.comp (X ^ p) :=
      IsFractionRing.injective k[X] (RatFunc k) hmul
    have hQc_ne : Q.comp (X ^ p) ≠ 0 := fun h => hQ0 (by rw [h, map_zero])
    have hPc_ne : P.comp (X ^ p) ≠ 0 := by
      rw [hpoly]
      exact mul_ne_zero X_ne_zero hQc_ne
    have hdeg := congr_arg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_mul X_ne_zero hQc_ne, Polynomial.natDegree_X,
      Polynomial.natDegree_comp, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow] at hdeg
    have hp2 : 2 ≤ p := hp.out.two_le
    have hmod := congr_arg (· % p) hdeg
    simp [Nat.add_mod, Nat.mod_eq_of_lt hp.out.one_lt] at hmod

/-- The extension `k(t) / k(t ^ p)` inside `TransClosure k` has inseparable degree `p`. -/
lemma insepExp_partFrob :
    ∀ (σ₀ : TransClosure k ≃ₐ[k] TransClosure k),
      σ₀ (transGen k) = transGen k ^ p →
      relInsepVal p ({transGen k} : Finset (TransClosure k)) σ₀ = -1 := by
  intro σ₀ hσ₀
  let F₀ := IntermediateField.adjoin k ({transGen k} : Set (TransClosure k))
  let F₁ := F₀.map σ₀.toAlgHom
  have hF₁_eq : F₁ = IntermediateField.adjoin k ({transGen k ^ p} : Set (TransClosure k)) := by
    dsimp only [F₁, F₀]
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    change IntermediateField.adjoin k {σ₀ (transGen k)} = _
    rw [hσ₀]
  have hle : F₁ ≤ F₀ := by
    rw [hF₁_eq, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact pow_mem (IntermediateField.subset_adjoin k _ (Set.mem_singleton _)) p
  let S₀ : Finset (TransClosure k) := {transGen k}
  have halg₀ : Algebra.IsAlgebraic (IntermediateField.adjoin k (S₀ : Set (TransClosure k)))
      (TransClosure k) := by
    rw [Finset.coe_singleton]
    exact isAlgebraic_adjoin_transGen k
  have hF₀_fin : F₀ = IntermediateField.adjoin k (S₀ : Set (TransClosure k)) := by
    rw [Finset.coe_singleton]
  have hle' :
      (IntermediateField.adjoin k (S₀ : Set (TransClosure k))).map σ₀.toAlgHom ≤ F₀ := by
    rw [← hF₀_fin]
    exact hle
  have hval := relInsepVal_eq_of_le p S₀ halg₀ σ₀ S₀ hF₀_fin hF₀_fin.symm.le hle'
  have hrefl0 : insepExp p hF₀_fin.symm.le = 0 := by
    have : insepExp p hF₀_fin.symm.le = insepExp p (le_refl F₀) := by
      congr! 1
      exact hF₀_fin.symm
    rw [this, insepExp_refl]
  have hle_eq : insepExp p hle' = insepExp p hle := by
    congr! 1
    exact congr_arg (IntermediateField.map σ₀.toAlgHom) hF₀_fin.symm
  rw [hrefl0, hle_eq] at hval
  suffices hdeg : interInsepDeg hle = p by
    have hexp : insepExp p hle = 1 := by
      dsimp only [insepExp]
      rw [hdeg, padicValNat_self]
    rw [hexp] at hval
    simpa using hval
  let : Algebra ↥F₁ ↥F₀ := (IntermediateField.inclusion hle).toAlgebra
  have : CharP ↥F₀ p := charP_of_injective_algebraMap (algebraMap k ↥F₀).injective p
  have : CharP ↥F₁ p := charP_of_injective_algebraMap (algebraMap k ↥F₁).injective p
  have : ExpChar F₁ p := ExpChar.prime hp.out
  -- Step 1: `F₀ / F₁` is purely inseparable (since `x ^ p ∈ F₁` for every `x ∈ F₀`), so
  -- `Field.finInsepDegree F₁ F₀ = Module.finrank F₁ F₀`.
  have hpow_mem : ∀ x : F₀, (x : TransClosure k) ^ p ∈ F₁ := by
    have hsub : F₀ ≤
        { carrier := {y : TransClosure k | y ^ p ∈ F₁}
          add_mem' := fun {a b} ha hb => by
            change (a + b) ^ p ∈ F₁
            rw [add_pow_char]
            exact F₁.add_mem ha hb
          zero_mem' := by
            change (0 : TransClosure k) ^ p ∈ F₁
            rw [zero_pow hp.out.ne_zero]
            exact F₁.zero_mem
          mul_mem' := fun {a b} ha hb => by
            change (a * b) ^ p ∈ F₁
            rw [mul_pow]
            exact F₁.mul_mem ha hb
          one_mem' := by change (1 : TransClosure k) ^ p ∈ F₁; rw [one_pow]; exact F₁.one_mem
          inv_mem' := fun {a} ha => by
            change a⁻¹ ^ p ∈ F₁
            rw [inv_pow]
            exact F₁.inv_mem ha
          algebraMap_mem' := fun c => by
            change (algebraMap k (TransClosure k) c) ^ p ∈ F₁
            rw [← map_pow]
            exact F₁.algebraMap_mem (c ^ p) } := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      change transGen k ^ p ∈ F₁
      rw [hF₁_eq]
      exact IntermediateField.subset_adjoin k _ (Set.mem_singleton _)
    exact fun x => hsub x.2
  have hpure : IsPurelyInseparable F₁ F₀ := by
    rw [isPurelyInseparable_iff_pow_mem F₁ p]
    intro x
    refine ⟨1, ⟨(x : TransClosure k) ^ p, hpow_mem x⟩, ?_⟩
    rw [pow_one]
    ext
    rfl
  have hsep_bot : separableClosure F₁ F₀ = ⊥ :=
    eq_bot_iff.mpr (separableClosure_le F₁ F₀ ⊥)
  have hinsep_eq : Field.finInsepDegree F₁ F₀ = Module.finrank F₁ F₀ := by
    unfold Field.finInsepDegree
    rw [hsep_bot]
    exact IntermediateField.finrank_bot'
  change Field.finInsepDegree F₁ F₀ = p
  rw [hinsep_eq]
  -- Step 2: `F₀ = F₁⟮t₀⟯`, where `t₀ = ⟨transGen k, _⟩` has `t₀ ^ p ∈ F₁` and `t₀ ∉ F₁`,
  -- so `X ^ p - C (t₀ ^ p)` is irreducible over `F₁` (purely inseparable of prime exponent `p`),
  -- giving `Module.finrank F₁ F₀ = p`.
  let t₀ : F₀ := ⟨transGen k, IntermediateField.subset_adjoin k _ (Set.mem_singleton _)⟩
  let a₁ : F₁ := ⟨transGen k ^ p, hpow_mem t₀⟩
  have hadj : IntermediateField.adjoin F₁ ({t₀} : Set F₀) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    let E : IntermediateField k (TransClosure k) :=
      { carrier := {z : TransClosure k | ∃ hz : z ∈ F₀,
          (⟨z, hz⟩ : F₀) ∈ IntermediateField.adjoin F₁ ({t₀} : Set F₀)}
        add_mem' := by
          rintro _ _ ⟨ha, h1⟩ ⟨hb, h2⟩
          exact ⟨F₀.add_mem ha hb, add_mem h1 h2⟩
        zero_mem' := ⟨F₀.zero_mem, zero_mem _⟩
        mul_mem' := by
          rintro _ _ ⟨ha, h1⟩ ⟨hb, h2⟩
          exact ⟨F₀.mul_mem ha hb, mul_mem h1 h2⟩
        one_mem' := ⟨F₀.one_mem, one_mem _⟩
        inv_mem' := by rintro _ ⟨ha, h1⟩; exact ⟨F₀.inv_mem ha, inv_mem h1⟩
        algebraMap_mem' := fun c =>
          ⟨F₀.algebraMap_mem c,
            IntermediateField.algebraMap_mem _ (algebraMap k F₁ c)⟩ }
    have hFE : F₀ ≤ E := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨t₀.2, IntermediateField.subset_adjoin F₁ _ (Set.mem_singleton _)⟩
    obtain ⟨_, hy'⟩ := hFE hy
    exact hy'
  have ht_notMem : transGen k ∉ F₁ := by
    intro hmem
    apply X_notMem_partFrob_fieldRange p k
    have hF₁_range : F₁ ≤
        ((IsScalarTower.toAlgHom k (RatFunc k) (TransClosure k)).comp
          (ratFuncPartFrob p k)).fieldRange := by
      rw [hF₁_eq, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      refine ⟨RatFunc.X, ?_⟩
      simp [AlgHom.comp_apply, ratFuncPartFrob_X, map_pow, transGen]
    obtain ⟨g, hg⟩ := hF₁_range hmem
    refine ⟨g, ?_⟩
    exact RingHom.injective (algebraMap (RatFunc k) (TransClosure k)) hg
  have hno_root : ∀ b : F₁, b ^ p ≠ a₁ := by
    intro b hb
    apply ht_notMem
    have h1 : (b : TransClosure k) ^ p = transGen k ^ p := by
      have := congr_arg (fun z : F₁ => (z : TransClosure k)) hb
      simpa [a₁] using this
    have hsub : ((b : TransClosure k) - transGen k) ^ p = 0 := by
      rw [sub_pow_char, h1, sub_self]
    have heq : (b : TransClosure k) = transGen k :=
      sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
    exact heq ▸ b.2
  -- Show `X ^ p - C a₁` is irreducible over `F₁`: in `F₀[X]` it equals `(X - C t₀) ^ p`, so any
  -- monic factor `g ∈ F₁[X]` of degree `1 ≤ m < p` equals `(X - C t₀) ^ m`, forcing `t₀ ^ m ∈ F₁`;
  -- combined with `t₀ ^ p ∈ F₁` and `gcd(m, p) = 1`, Bézout gives `t₀ ∈ F₁`, contradiction!
  have hirr : Irreducible (X ^ p - C a₁ : F₁[X]) := by
    have hnu : ¬ IsUnit (X ^ p - C a₁ : F₁[X]) :=
      not_isUnit_of_natDegree_pos _ (by rw [Polynomial.natDegree_X_pow_sub_C]; exact hp.out.pos)
    refine ⟨hnu, ?_⟩
    rintro g q hgq
    by_cases hgu : IsUnit g
    · exact Or.inl hgu
    by_cases hqu : IsUnit q
    · exact Or.inr hqu
    exfalso
    have hg0 : g ≠ 0 := fun h => by
      rw [h, zero_mul] at hgq
      exact (Polynomial.monic_X_pow_sub_C a₁ hp.out.ne_zero).ne_zero hgq
    have hq0 : q ≠ 0 := fun h => by
      rw [h, mul_zero] at hgq
      exact (Polynomial.monic_X_pow_sub_C a₁ hp.out.ne_zero).ne_zero hgq
    have hgd : 0 < g.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_ne_zero_of_nonunit hg0 hgu)
    have hqd : 0 < q.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_ne_zero_of_nonunit hq0 hqu)
    have hsum : g.natDegree + q.natDegree = p := by
      rw [← Polynomial.natDegree_mul hg0 hq0, ← hgq, Polynomial.natDegree_X_pow_sub_C]
    let g₁ : F₁[X] := C g.leadingCoeff⁻¹ * g
    have hg₁_mon : g₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0)]
    have hg₁_deg : g₁.natDegree = g.natDegree := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0))]
    have hg₁_dvd : (g₁.map (algebraMap F₁ F₀)) ∣ (X - C t₀ : F₀[X]) ^ p := by
      have hfac : (X ^ p - C a₁ : F₁[X]).map (algebraMap F₁ F₀) = (X - C t₀ : F₀[X]) ^ p := by
        rw [sub_pow_char, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_C, ← C_pow]
        rfl
      rw [← hfac, hgq]
      refine Polynomial.map_dvd (algebraMap F₁ F₀)
        (dvd_mul_of_dvd_left ⟨C g.leadingCoeff, ?_⟩ q)
      dsimp only [g₁]
      rw [mul_comm (C g.leadingCoeff⁻¹) g, mul_assoc, ← C_mul,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0), C_1, mul_one]
    have hirr_lin : Irreducible (X - C t₀ : F₀[X]) := Polynomial.irreducible_X_sub_C t₀
    obtain ⟨m, _, hassoc⟩ := (dvd_prime_pow hirr_lin.prime p).mp hg₁_dvd
    have hg₁_eq : g₁.map (algebraMap F₁ F₀) = (X - C t₀ : F₀[X]) ^ m :=
      eq_of_monic_of_associated (hg₁_mon.map (algebraMap F₁ F₀))
        ((Polynomial.monic_X_sub_C t₀).pow m) hassoc
    have hm_eq : m = g.natDegree := by
      have hd := congr_arg Polynomial.natDegree hg₁_eq
      rw [hg₁_mon.natDegree_map, hg₁_deg, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one] at hd
      exact hd.symm
    have hcoeff : ((-t₀) ^ m : F₀) = algebraMap F₁ F₀ (g₁.coeff 0) := by
      have h0 := congr_arg (fun R : F₀[X] => R.coeff 0) hg₁_eq
      rw [Polynomial.coeff_map] at h0
      rw [h0, Polynomial.coeff_zero_eq_eval_zero]
      simp
    have htm_mem : (t₀ ^ m : F₀) ∈ Set.range (algebraMap F₁ F₀) := by
      by_cases he : Even m
      · rw [he.neg_pow] at hcoeff
        exact ⟨g₁.coeff 0, hcoeff.symm⟩
      · have ho : Odd m := Nat.not_even_iff_odd.mp he
        rw [ho.neg_pow] at hcoeff
        exact ⟨-g₁.coeff 0, by rw [map_neg, ← hcoeff, neg_neg]⟩
    obtain ⟨bm, hbm⟩ := htm_mem
    have hcop : Nat.Coprime m p :=
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    -- Bézout: `u * m + v * p = 1` in `ℤ`, so `t₀ = (t₀ ^ m) ^ u * (t₀ ^ p) ^ v ∈ F₁`.
    have ht₀0 : (t₀ : F₀) ≠ 0 := by
      intro h0
      apply ht_notMem
      have : transGen k = 0 := congr_arg Subtype.val h0
      rw [this]
      exact F₁.zero_mem
    have hbm0 : bm ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hbm
      exact pow_ne_zero m ht₀0 hbm.symm
    have ha₁0 : a₁ ≠ 0 := fun h0 => by
      have : (t₀ : F₀) ^ p = 0 := by
        change (algebraMap F₁ F₀ a₁) = 0
        rw [h0, map_zero]
      exact pow_ne_zero p ht₀0 this
    let b : F₁ := bm ^ (Nat.gcdA m p) * a₁ ^ (Nat.gcdB m p)
    have hb_eq : algebraMap F₁ F₀ b = t₀ := by
      simp only [b, map_mul, map_zpow₀, hbm]
      have ha₁_eq : algebraMap F₁ F₀ a₁ = t₀ ^ p := by ext; rfl
      rw [ha₁_eq, ← zpow_natCast t₀ m, ← zpow_natCast t₀ p, ← zpow_mul, ← zpow_mul,
        ← zpow_add₀ ht₀0]
      have hbez : (m : ℤ) * Nat.gcdA m p + (p : ℤ) * Nat.gcdB m p = 1 := by
        simpa [hcop.gcd_eq_one, mul_comm] using (Nat.gcd_eq_gcd_ab m p).symm
      rw [hbez, zpow_one]
    exact hno_root b (by
      apply (algebraMap F₁ F₀).injective
      rw [map_pow, hb_eq]
      ext
      rfl)
  have hroot : Polynomial.aeval t₀ (X ^ p - C a₁ : F₁[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.mpr (Subtype.ext rfl)
  have hmin : minpoly F₁ t₀ = X ^ p - C a₁ :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot
      (Polynomial.monic_X_pow_sub_C a₁ hp.out.ne_zero)).symm
  have hfr : Module.finrank F₁ (IntermediateField.adjoin F₁ ({t₀} : Set F₀)) = p := by
    rw [IntermediateField.adjoin.finrank
      ⟨X ^ p - C a₁, Polynomial.monic_X_pow_sub_C a₁ hp.out.ne_zero, hroot⟩,
      hmin, Polynomial.natDegree_X_pow_sub_C]
  have htop_fr : Module.finrank F₁ (⊤ : IntermediateField F₁ F₀) = Module.finrank F₁ F₀ :=
    LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
  rw [← htop_fr, ← hadj, hfr]

/-- Lifting the partial Frobenius `X ↦ X ^ p` on `RatFunc k` via `IsAlgClosure` produces a
`k`-algebra automorphism `σ₀ ∈ TransClosure k ≃ₐ[k] TransClosure k` sending `t ↦ t ^ p`. -/
lemma exists_partFrobAut :
    ∃ σ₀ : TransClosure k ≃ₐ[k] TransClosure k, σ₀ (transGen k) = transGen k ^ p := by
  let F := RatFunc k
  let K := TransClosure k
  let φ : F →ₐ[k] F := ratFuncPartFrob p k
  let L : Subfield F := φ.fieldRange.toSubfield
  let eFL : F ≃+* L := RingEquiv.ofBijective
    (φ.toRingHom.codRestrict L fun x => ⟨x, rfl⟩)
    ⟨fun _ _ hab => φ.injective (Subtype.ext_iff.mp hab),
     fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have : Algebra.IsAlgebraic L F := by
    refine ⟨fun f => ?_⟩
    have hfp : f ^ p ∈ L := by
      induction f using RatFunc.induction_on' with
      | _pq P Q _ =>
        have hdiv : RatFunc.mk P Q =
            algebraMap k[X] F P / algebraMap k[X] F Q := by
          rw [RatFunc.mk_eq_div]
        have hpoly : ∀ R : k[X], (algebraMap k[X] F R) ^ p ∈ L := by
          intro R
          induction R using Polynomial.induction_on' with
          | add a b ha hb =>
            rw [map_add, add_pow_char]
            exact L.add_mem ha hb
          | monomial n c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_pow,
              RatFunc.algebraMap_C, ← map_pow]
            refine L.mul_mem ⟨algebraMap k F (c ^ p), φ.commutes (c ^ p)⟩ ?_
            rw [← pow_mul, mul_comm, pow_mul]
            exact L.pow_mem ⟨RatFunc.X, ratFuncPartFrob_X p k⟩ n
        rw [hdiv, div_pow]
        exact L.div_mem (hpoly P) (hpoly Q)
    exact ⟨X ^ p - C (⟨f ^ p, hfp⟩ : L),
      (Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero).ne_zero, by
        simp only [map_sub, map_pow, aeval_X, aeval_C]
        exact sub_eq_zero.mpr rfl⟩
  have : IsAlgClosure L K := IsAlgClosure.ofAlgebraic L F K
  obtain ⟨e, he⟩ := IsAlgClosure.equivOfEquivAux K K eFL
  refine ⟨{ e with
    commutes' := fun c => by
      have h1 := RingHom.congr_fun he (algebraMap k F c)
      simp only [RingHom.coe_comp, Function.comp_apply] at h1
      have h2 : (eFL (algebraMap k F c) : F) = algebraMap k F c := φ.commutes c
      have h3 : algebraMap k K c = algebraMap F K (algebraMap k F c) :=
        IsScalarTower.algebraMap_apply k F K c
      change e.toRingHom (algebraMap k K c) = algebraMap k K c
      rw [h3, h1]
      exact congr_arg (algebraMap F K) h2 }, ?_⟩
  have h1 := RingHom.congr_fun he RatFunc.X
  simp only [RingHom.coe_comp, Function.comp_apply] at h1
  change e.toRingHom (algebraMap F K RatFunc.X) = (algebraMap F K RatFunc.X) ^ p
  rw [h1, ← map_pow]
  have h2 : (eFL RatFunc.X : F) = RatFunc.X ^ p := ratFuncPartFrob_X p k
  exact congr_arg (algebraMap F K) h2

include hp in
/-- For every field `k` of prime characteristic `p` and `K = AlgebraicClosure (RatFunc k)`, the
canonical relative inseparable-degree homomorphism `(K ≃ₐ[k] K) →* Multiplicative ℤ` is
**surjective**. -/
theorem exists_surjective_hom_to_int :
    ∃ ν : (TransClosure k ≃ₐ[k] TransClosure k) →* Multiplicative ℤ,
      Function.Surjective ν := by
  have halg₀ : Algebra.IsAlgebraic
      (IntermediateField.adjoin k
        (({transGen k} : Finset (TransClosure k)) : Set (TransClosure k)))
      (TransClosure k) := by
    rw [Finset.coe_singleton]
    exact isAlgebraic_adjoin_transGen k
  let ν := relInsepHom p ({transGen k} : Finset (TransClosure k)) halg₀
  obtain ⟨σ₀, hσ₀_t⟩ := exists_partFrobAut p k
  have hσ₀ : ν σ₀ = Multiplicative.ofAdd (-1 : ℤ) :=
    congr_arg Multiplicative.ofAdd (insepExp_partFrob p k σ₀ hσ₀_t)
  refine ⟨ν, fun z => ⟨σ₀ ^ (-Multiplicative.toAdd z), ?_⟩⟩
  rw [map_zpow, hσ₀, ← ofAdd_zsmul]
  simp

include hp in
/-- For every field `k` of prime characteristic `p`, `K = AlgebraicClosure (RatFunc k)`, and every
integer `n ≥ 1`, `K ≃ₐ[k] K` admits a normal finite-index subgroup of exact index `n`. -/
theorem exists_normal_subgroup_of_index (n : ℕ) (hn : 1 ≤ n) :
    ∃ H : Subgroup (TransClosure k ≃ₐ[k] TransClosure k),
      H.Normal ∧ H.FiniteIndex ∧ H.index = n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ν, hν⟩ := exists_surjective_hom_to_int p k
  let π : Multiplicative ℤ →* Multiplicative (ZMod n) :=
    { toFun := fun z => Multiplicative.ofAdd ((Multiplicative.toAdd z : ℤ) : ZMod n)
      map_one' := by simp
      map_mul' := fun a b => by simp [← ofAdd_add] }
  have hπ : Function.Surjective π := fun w => by
    refine ⟨Multiplicative.ofAdd ((Multiplicative.toAdd w).val : ℤ), ?_⟩
    simp [π]
  let ψ := π.comp ν
  have hψ : Function.Surjective ψ := hπ.comp hν
  refine ⟨ψ.ker, ψ.normal_ker, inferInstance, ?_⟩
  rw [Subgroup.index_ker, show ψ.range = ⊤ from MonoidHom.range_eq_top.mpr hψ]
  simp [Nat.card_eq_fintype_card, ZMod.card]

include hp in
/-- Whenever `n ≥ 2`, `K ≃ₐ[k] K` has a proper normal subgroup of finite index `n`. -/
theorem exists_proper_finiteIndex_normal_subgroup (n : ℕ) (hn : 2 ≤ n) :
    ∃ H : Subgroup (TransClosure k ≃ₐ[k] TransClosure k),
      H.Normal ∧ H.FiniteIndex ∧ H.index = n ∧ H ≠ ⊤ := by
  obtain ⟨H, hN, hF, hI⟩ := exists_normal_subgroup_of_index p k n (by omega)
  refine ⟨H, hN, hF, hI, ?_⟩
  rintro rfl
  rw [Subgroup.index_top] at hI
  omega

end TranscendentalFrobenius

section UniversePolymorphic

private lemma fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

attribute [local instance] fact_prime_two

/-- Base field `k₀ = AlgebraicClosure (ZMod 2)` in `Type 0`. -/
abbrev BaseField2 : Type := AlgebraicClosure (ZMod 2)

/-- Transcendental extension `K₀ = AlgebraicClosure (RatFunc k₀)` in `Type 0`. -/
abbrev TransField2 : Type := TransClosure BaseField2

/-- Canonical `Algebra (ULift.{u} BaseField2) (ULift.{v} TransField2)` instance across arbitrary
universe levels `u, v`. -/
noncomputable local instance uliftTransAlgebra :
    Algebra (ULift.{u} BaseField2) (ULift.{v} TransField2) :=
  RingHom.toAlgebra
    { toFun := fun c => ULift.up (algebraMap BaseField2 TransField2 (ULift.down c))
      map_one' := congr_arg ULift.up (map_one _)
      map_mul' := fun a b => congr_arg ULift.up (map_mul _ (ULift.down a) (ULift.down b))
      map_zero' := congr_arg ULift.up (map_zero _)
      map_add' := fun a b => congr_arg ULift.up (map_add _ (ULift.down a) (ULift.down b)) }

lemma isAlgClosed_ulift {F : Type} [Field F] [IsAlgClosed F] :
    IsAlgClosed (ULift.{u} F) :=
  IsAlgClosed.of_exists_root (ULift.{u} F) fun P _ hPirr => by
    let e : ULift.{u} F ≃+* F := ULift.ringEquiv
    have hne : (P.map e.toRingHom).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective e.injective]
      exact hPirr.degree_pos.ne'
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (P.map e.toRingHom) hne
    refine ⟨e.symm r, ?_⟩
    change Polynomial.eval (e.symm r) P = 0
    apply e.injective
    change e.toRingHom (Polynomial.eval (e.symm r) P) = e.toRingHom 0
    rw [map_zero, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id,
      ← Polynomial.eval_map, show e.toRingHom (e.symm r) = r from e.apply_symm_apply r]
    exact hr

/-- **Answer to MathOverflow 503569** (universe-polymorphic): for every pair of universe levels
`u, v`, there exists a transcendental field extension `K / k` with both `k : Type u` and
`K : Type v` algebraically closed (of prime characteristic `p > 0`, instantiated at `p = 2` with
`k ≃ AlgebraicClosure (ZMod 2)` and `K ≃ AlgebraicClosure (RatFunc k)`) such that `K ≃ₐ[k] K` has
a proper subgroup of finite index. -/
theorem mathoverflow_503569 :
    ¬ (∀ (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
        [IsAlgClosed k] [IsAlgClosed K], ¬ Algebra.IsAlgebraic k K →
        ∀ H : Subgroup (K ≃ₐ[k] K), H.FiniteIndex → H = ⊤) := by
  intro hall
  have : CharP BaseField2 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) BaseField2).injective 2
  have : IsAlgClosed (ULift.{u} BaseField2) := isAlgClosed_ulift.{u}
  have : IsAlgClosed (ULift.{v} TransField2) := isAlgClosed_ulift.{v}
  have htrans : ¬ Algebra.IsAlgebraic (ULift.{u} BaseField2) (ULift.{v} TransField2) := by
    intro halg
    apply not_isAlgebraic_transClosure BaseField2
    refine ⟨fun x => ?_⟩
    obtain ⟨P, hP0, hPx⟩ := halg.isAlgebraic (ULift.up x)
    let ek : ULift.{u} BaseField2 ≃+* BaseField2 := ULift.ringEquiv
    refine ⟨P.map ek.toRingHom,
      (Polynomial.map_ne_zero_iff ek.injective).mpr hP0, ?_⟩
    have hdown : ULift.down (Polynomial.aeval (ULift.up x) P) = 0 :=
      congr_arg ULift.down hPx
    let dHom : ULift.{v} TransField2 →+* TransField2 := ULift.ringEquiv.toRingHom
    have hdown' : dHom (Polynomial.eval₂
        (algebraMap (ULift.{u} BaseField2) (ULift.{v} TransField2)) (ULift.up x) P) = 0 := hdown
    rw [Polynomial.hom_eval₂] at hdown'
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hdown'
  let grpEquiv :
      ((ULift.{v} TransField2) ≃ₐ[ULift.{u} BaseField2] (ULift.{v} TransField2)) ≃*
        (TransField2 ≃ₐ[BaseField2] TransField2) :=
    { toFun := fun σ =>
        { toFun := fun x => (σ (ULift.up x)).down
          invFun := fun x => (σ.symm (ULift.up x)).down
          left_inv := fun x => by simp [ULift.up_down]
          right_inv := fun x => by simp [ULift.up_down]
          map_mul' := fun x y => congr_arg ULift.down (map_mul σ (ULift.up x) (ULift.up y))
          map_add' := fun x y => congr_arg ULift.down (map_add σ (ULift.up x) (ULift.up y))
          commutes' := fun c => congr_arg ULift.down (σ.commutes (ULift.up c)) }
      invFun := fun σ =>
        { toFun := fun x => ULift.up (σ x.down)
          invFun := fun x => ULift.up (σ.symm x.down)
          left_inv := fun x => by ext; simp
          right_inv := fun x => by ext; simp
          map_mul' := fun x y => congr_arg ULift.up (map_mul σ x.down y.down)
          map_add' := fun x y => congr_arg ULift.up (map_add σ x.down y.down)
          commutes' := fun c => congr_arg ULift.up (σ.commutes c.down) }
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl
      map_mul' := fun _ _ => by ext; rfl }
  obtain ⟨H₀, _, hF₀, _, hne₀⟩ :=
    exists_proper_finiteIndex_normal_subgroup 2 BaseField2 2 (by omega)
  let H : Subgroup ((ULift.{v} TransField2) ≃ₐ[ULift.{u} BaseField2] (ULift.{v} TransField2)) :=
    H₀.comap grpEquiv.toMonoidHom
  have hF : H.FiniteIndex := by
    have hidx : H.index = H₀.index := Subgroup.index_comap_of_surjective H₀ grpEquiv.surjective
    exact ⟨by rw [hidx]; exact hF₀.index_ne_zero⟩
  have htop : H = ⊤ :=
    hall (ULift.{u} BaseField2) (ULift.{v} TransField2) htrans H hF
  apply hne₀
  rw [eq_top_iff]
  intro σ _
  have hmem : grpEquiv.symm σ ∈ H := htop ▸ Subgroup.mem_top _
  simpa [H] using hmem

end UniversePolymorphic

end Mathoverflow503569


set_option linter.hashCommand false in
/--
info: 'Mathoverflow503569.mathoverflow_503569' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow503569.mathoverflow_503569

set_option linter.hashCommand false in
/--
info: 'Mathoverflow503569.exists_surjective_hom_to_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow503569.exists_surjective_hom_to_int

set_option linter.hashCommand false in
/--
info: 'Mathoverflow503569.exists_normal_subgroup_of_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow503569.exists_normal_subgroup_of_index
