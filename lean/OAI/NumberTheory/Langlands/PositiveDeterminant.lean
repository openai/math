module

public import OAI.NumberTheory.Langlands.BlochKato.Positive.Translates
public import OAI.NumberTheory.Langlands.FRep.Tensor
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.CoefficientComparison

/-!
# Determinant density via lowering weights

Ad Lie has strictly negative weights: elements U act trivially on the
associated graded, so Lie is contained in the space of endomorphisms
lowering the weight filtration. Apply Frobenius density.

If a map lowers all steps by one, it lies in the negative-weight part of
the representation of linear maps (in fact the converse holds too, via
tensor compatibility).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Function
open scoped TensorProduct

section

variable {k G : Type} [Field k] [Group G] (X Y : FRep k G)

private theorem lowering_embedding :
    ∃ f : (X.linHom Y).Hom (X.tensor Y.dual).dual,
      Injective f ∧ ∀ u x a, (X.tensor Y.dual).pair (f u) (x ⊗ₜ[k] a) =
        Y.pair a (X.linEval Y u x) := by
  let F : (X →ₗ[k] Y) →ₗ[k] (X ⊗[k] Y.dual →ₗ[k] k) :=
    (TensorProduct.lift.equiv (RingHom.id k) _ _ _).toLinearMap ∘ₗ
    Y.pair.flip.compRight k
  have eq (u) (x) (a) : F u (x ⊗ₜ[k] a) = Y.pair a (u x) := rfl
  refine ⟨Hom.mk' _ _ F ?_, ?_, eq⟩
  · intro g u
    apply LinearMap.ext
    intro z
    change F _ z = F u (TensorProduct.map _ _ z)
    induction z using TensorProduct.inductionOn with
    | add _ _ h k => rw [map_add, map_add, map_add, h, k]
    | tmul x y =>
      rw [TensorProduct.map_tmul, eq, eq]
      rw [ρ_dual, inv_inv]
      rfl
  · intro u v h
    apply LinearMap.ext
    intro x
    by_contra ne
    obtain ⟨a, ha⟩ := Module.Projective.exists_dual_eq_one k (sub_ne_zero.mpr ne)
    have he : F u = F v := h
    have he' : a _ = a _ := LinearMap.congr_fun he (x ⊗ₜ[k] a)
    rw [map_sub, he', sub_self] at ha
    exact zero_ne_one ha

end

variable [PeriodRings] [GeoAPI] [GeoWeightPurity] [WeightFiltrationTheory]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X Y : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}

/-- Negative-weight maps, or any other range of weights, via change in filtration. -/
theorem Geometric.mem_weightFil_linHom (hx : X.Geometric) (hy : Y.Geometric)
    {j : ℤ} (u : X →ₗ[QpBar p] Y)
    (h : ∀ i, ∀ x ∈ X.weightFil ι i, u x ∈ Y.weightFil ι (i + j)) :
    u ∈ (X.linHom Y).weightFil ι j := by
  obtain ⟨f, inj, ef⟩ := lowering_embedding X Y
  have hg := hx.tensor hy.dual
  rw [← (hg.dual.mixed ι).fil_comap f inj]
  apply ((hg.mixed ι).dual_mem_iff (hg.dual.mixed ι).toHasWeightFiltration j (f u)).mpr
  let q := (X.tensor Y.dual).pair (f u)
  change ((X.tensor Y.dual).weightFil ι _).toSubmodule ≤ q.ker
  rw [hx.weightFil_tensor hy.dual]
  apply tensorFil_le
  intro i x hx a ha
  change q (x ⊗ₜ[QpBar p] a) = 0
  rw [show q = _ from rfl, ef]
  apply ((hy.mixed ι).dual_mem_iff (hy.dual.mixed ι).toHasWeightFiltration _ _).mp ha
  rw [show -(-j - 1 - i) - 1 = i + j by omega]
  exact h i x hx

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.BlochKato.Positive

open _root_.Filter FRep LAG

variable {p : ℕ} [Fact p.Prime]
  {F : Type} [Field F] [NumberField F]

private theorem dense_nonzero [PNT.FrobeniusDensity]
    {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)}
    (h : X.WeightsIn ι (Set.Iic (-1))) :
    Dense {g | LinearMap.det (1 - X.ρ g) ≠ 0} := by
  refine (PNT.FrobeniusDensity.dense_geometric (degreeOne_le_cofinite h)).mono ?_
  rintro _ ⟨v, hv, g, rfl⟩ e
  obtain ⟨j, hj, z⟩ := hv 1 (by
    rw [gFrobRoots, ← X.roots_conj g]
    apply (Polynomial.mem_roots (X.charpoly_monic _).ne_zero).mpr
    rw [Polynomial.IsRoot, charpoly, LinearMap.eval_charpoly, map_one]
    exact e)
  have hj' : (j : ℝ) < 0 := by exact_mod_cast lt_of_le_of_lt hj (by decide : (-1 : ℤ) < 0)
  rw [map_one, norm_one] at z
  have hq : 1 < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
  have lt := Real.strictMono_rpow_of_base_gt_one hq
    (div_neg_of_neg_of_pos hj' (by norm_num : (0 : ℝ) < 2))
  beta_reduce at lt
  rw [Real.rpow_zero, ← z] at lt
  exact lt_irrefl _ lt

variable [PeriodRings] [WeightFiltrationTheory]
  {H : Type} [Group H] [Coord (QpBar p) H]
  {Y : FRep (QpBar p) H}
  {φ : AbsGal F →* H}

private theorem lowers (h : (Y.comp φ).Geometric)
    (a : Y.Algebraic) (d : ZDense (QpBar p) (Set.range φ))
    (ι : QpBar p ≃+* ℂ) {g : H} (hg : g ∈ radical Y)
    (i : ℤ) :
    ∀ x ∈ (Y.comp φ).weightFil ι i,
      (Y.ρ g - 1) x ∈ (Y.comp φ).weightFil ι (i + -1) := by
  let m := h.mixed ι
  have ss := (m.geometric_gr i).pure_semisimple (m.weight_gr i)
  unfold weightGr at ss
  rw [← sub_eq_add_neg]
  obtain ⟨S, e⟩ := a.compSub_surjective d ((Y.comp φ).weightFil ι i)
  obtain ⟨T, e'⟩ := a.compSub_surjective d ((Y.comp φ).weightFil ι (i - 1))
  rw [← e, ← e'] at ss ⊢
  have hz := Y.isSubquotient_subquot S T
  have ss' := ((a.of_subquotient hz).semisimple_comp_iff d).mp ss
  have eq := (mem_radical Y).mp hg _ ss' hz
  intro x hx
  let y : Y.sub S := ⟨x, hx⟩
  apply (Y.mkSubquot_eq_zero S T ((Y.sub S).ρ g y - y)).mp
  rw [map_sub, (Y.mkSubquot S T).comm, eq, Module.End.one_apply, sub_self]

variable [GeoAPI] [GeoWeightPurity]

theorem weights_adjoint (h : (Y.comp φ).Geometric)
    (a : Y.Algebraic) (d : ZDense (QpBar p) (Set.range φ))
    (ι : QpBar p ≃+* ℂ) :
    (((Y.linHom Y).sub (adjointSpace Y (radical Y) inferInstance)).comp φ).WeightsIn
      ι (Set.Iic (-1)) := by
  let B := adjointSpace Y (radical Y) inferInstance
  let E := (Y.comp φ).linHom (Y.comp φ)
  have le : (B.toSubmodule : Submodule (QpBar p) E) ≤
      (E.weightFil ι (-1)).toSubmodule := by
    exact tangent_le (V := Y) (E.weightFil ι (-1)).toSubmodule (by
      rintro _ ⟨g, hg, rfl⟩
      exact h.mem_weightFil_linHom h _ (lowers h a d ι hg))
  refine ((((h.linHom h).mixed ι).cut (-1)).low.of_embeds
    ⟨Hom.mk' _ _ (Submodule.inclusion le) ?_, Submodule.inclusion_injective le⟩)
  intro g v
  apply Subtype.ext
  change (Y.linHom Y).ρ (φ g) v.val = E.ρ g v.val
  unfold E
  rw [conj_ρ, conj_ρ, ← map_inv]
  rfl

theorem dense_Δ [PNT.FrobeniusDensity]
    (h : (Y.comp φ).Geometric)
    (a : Y.Algebraic) (d : ZDense (QpBar p) (Set.range φ))
    (top : ∀ f : H → QpBar p, Regular (QpBar p) f → Continuous (f ∘ φ)) :
    ZDense (QpBar p) {g | Δ Y (radical Y) inferInstance g ≠ 0} := by
  obtain ⟨ι⟩ := exists_padic_complex_equiv p
  have dense := dense_nonzero (weights_adjoint h a d ι)
  apply Set.eq_univ_of_forall
  intro x f hf eq
  apply d.mem_zClosure x hf
  rintro _ ⟨g, rfl⟩
  have c : IsClosed {σ | f (φ σ) = 0} :=
    isClosed_eq (top f (regular_iff_mem.mpr hf)) continuous_const
  change g ∈ {σ | f (φ σ) = 0}
  refine closure_minimal ?_ c (dense g)
  exact fun t ht => eq (φ t) ht

end OAI.NumberTheory.Langlands.BlochKato.Positive

namespace OAI.NumberTheory.Langlands.BlochKato.Positive

open FRep LAG

section

variable {k H : Type} [Field k] [Group H] [Coord k H]

/-- Assertions in pos:determinant, for the tautological representation Y.

* We include that `radical Y` is indeed the unipotent radical.
* We state “regular and nonzero on a dense subset”; i.e. nonzero
  locus is dense open (thus also dense open in every component).
* Factorization is of functions on points (i.e., constant on cosets).
  So automatically regular for the quotient structure, as usual.
* We include also pos:translates (without a field-of-definition
  restriction). -/
structure Determinant (Y : FRep k H) : Prop where
  radical_ok : IsRadical Y (radical Y)
  regular : Regular k (Δ Y (radical Y) inferInstance)
  dense : ZDense k {g | Δ Y (radical Y) inferInstance g ≠ 0}
  factors {f : H → k} (hf : Regular k f) (hc : ∀ g x, f (g * x * g⁻¹) = f x) :
    ∃ F' : H ⧸ radical Y → k, ∀ g : H, f g = F' g
  translates {f : H → k} (hf : Regular k f) (hc : ∀ g x, f (g * x * g⁻¹) = f x) :
    ∃ h : FiniteTranslates f, (translateRep h).Semisimple

variable {G : Type} [Group G]

/-- Algebraic monodromy. -/
noncomputable abbrev monodromy (X : FRep k G) : Subgroup (Module.End k X)ˣ :=
  zClosureGroup k X.ρ.asGroupHom.range

/-- Tautological representation of algebraic monodromy. -/
noncomputable def tautological (X : FRep k G) : FRep k (monodromy X) :=
  (taut k X).comp (monodromy X).subtype

end

variable [PeriodRings] [GeoAPI] [GeoWeightPurity] [WeightFiltrationTheory]
  [PNT.FrobeniusDensity]
  {p : ℕ} [Fact p.Prime]
  {F : Type} [Field F] [NumberField F]

/-- pos:determinant via mixed weights and character expansion. -/
theorem determinant {X : FRep (QpBar p) (AbsGal F)} (hx : X.Geometric) :
    Determinant (tautological X) := by
  let Y := tautological X
  let φ := zClosureRestrict (QpBar p) X.ρ.asGroupHom
  have d : ZDense (QpBar p) (Set.range φ) := zDense_range_zClosureRestrict _
  have g : (Y.comp φ).Geometric := hx
  have a : Y.Algebraic := (algebraic_taut X).comp _ regular_subtype_val
  have h : Generated Y φ := generated_taut _ _ g
  exact { radical_ok := h.isRadical a
          regular := regular_Δ Y (radical Y) inferInstance a
          dense := dense_Δ g a d h.continuous
          factors := fun hf hc => (h.translates d hf hc).2
          translates := fun hf hc => (h.translates d hf hc).1 }

end OAI.NumberTheory.Langlands.BlochKato.Positive
