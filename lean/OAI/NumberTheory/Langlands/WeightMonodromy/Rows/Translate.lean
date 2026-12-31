module

public import OAI.ArithmeticGeometry.Langlands.PEmbedding
public import OAI.NumberTheory.Langlands.LField.Basic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Rep
public import OAI.NumberTheory.Langlands.TranslatesCoefficient
public import OAI.NumberTheory.Langlands.TranslatesScalar
import OAI.NumberTheory.Langlands.GeoDescent
import OAI.NumberTheory.Langlands.Baire
import OAI.NumberTheory.Langlands.TranslatesOps
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.FiniteTranslates.TranslatesBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Exists

/-!
Translation representations and normalized rows.
-/

noncomputable section
open Module Set Function Submodule
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rows

open LinearAlgebra.Langlands

variable {G K : Type} [Group G] [TopologicalSpace G] [NormedField K] (R : Rows G K)

private def atOne : Dual K (R.ι → K) where
  toFun x := x ⬝ᵥ R.col 1
  map_add' _ _ := add_dotProduct ..
  map_smul' _ _ := smul_dotProduct ..

private theorem coeff_atOne (g : G) :
    R.atOne (R.act g (R.row 1)) = R.coeff g := by
  change _ ⬝ᵥ R.col 1 = _
  rw [R.act_row, mul_one, R.dot, inv_one, mul_one]

public theorem finiteTranslates : FiniteTranslates R.coeff :=
  .of_coeff R.rep _ _ R.coeff_atOne

public theorem iso_translateRep : R.rep.Iso (translateRep R.finiteTranslates) := by
  refine translateRep_iso R.rep _ _ R.coeff_atOne ?_ ?_ _
  · change span K (range fun g => R.act g (R.row 1)) = ⊤
    simpa only [R.act_row, mul_one] using R.span_row
  intro x hx
  change x = (0 : R.ι → K)
  refine ext_dot fun z => ?_
  rw [dotProduct_zero]
  have hz : z ∈ span K (range R.col) := R.span_col.ge trivial
  induction hz using span_induction with
  | mem z hz =>
    obtain ⟨g, rfl⟩ := hz
    specialize hx g⁻¹
    change R.act g⁻¹ x ⬝ᵥ R.col 1 = 0 at hx
    rwa [← dot_dotAdj, R.dotAdj_act_col, inv_inv, mul_one, dotProduct_comm] at hx
  | zero => rw [zero_dotProduct]
  | add _ _ _ _ h k => rw [add_dotProduct, h, k, add_zero]
  | smul _ _ _ h => rw [smul_dotProduct, h, smul_zero]

public theorem map_iso_translateRep {L : Type} [Field L] (j : K →+* L)
    {f : G → L} (h : FiniteTranslates f)
    {γ : L} (hγ : γ ≠ 0) (hf : ∀ g, j (R.coeff g) = γ * f g) :
    (R.rep.map j).Iso (translateRep h) := by
  refine ((R.iso_translateRep.map j).trans (translateRep_map _ _)).trans ?_
  have he : j ∘ R.coeff = γ • f := funext hf
  have hs : translateSpan (j ∘ R.coeff) = translateSpan f := by
    rw [he, translateSpan_smul hγ]
  exact ⟨{ toLinearEquiv := .ofEq _ _ hs
           isIntertwining' := fun _ => LinearMap.ext fun _ => rfl }⟩

omit [TopologicalSpace G] in
private theorem central_span {A : Type} [Ring A] [Algebra K A]
    (σ : G →* A) (hs : span K (range σ) = ⊤)
    (t : A →ₗ[K] K) (hm : ∀ x y, t (σ (x * y)) = t (σ (y * x))) (x y : A) :
    t (x * y) = t (y * x) := by
  have hx : x ∈ span K (range σ) := hs.ge trivial
  have hy : y ∈ span K (range σ) := hs.ge trivial
  induction hx, hy using span_induction₂ with
  | mem_mem _ _ hx hy =>
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, rfl⟩ := hy
    rw [← map_mul, ← map_mul, hm]
  | zero_left | zero_right => rw [zero_mul, mul_zero]
  | add_left _ _ _ _ _ _ h k | add_right _ _ _ _ _ _ h k =>
    rw [add_mul, mul_add, map_add, map_add, h, k]
  | smul_left _ _ _ _ _ h | smul_right _ _ _ _ _ h =>
    rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, h]

variable [ContinuousMul G] [CompactSpace G]

/-- Normalize rows from any continuous central function of finite translate rank,
already scaled to have sup norm one. -/
public theorem exists_translate {f : G → K} (h : FiniteTranslates f)
    (hc : Continuous f) (hm : ∀ x y, f (x * y) = f (y * x))
    (hn : ∀ g, ‖f g‖ ≤ 1) (hu : ∃ g, ‖f g‖ = 1) :
    ∃ R : Rows G K, R.coeff = f := by
  let X := translateRep h
  let A := Algebra.adjoin K (MonoidHom.mrange X.ρ : Set (End K X))
  let σ := X.ρ.codRestrict A fun _ => Algebra.subset_adjoin ⟨_, rfl⟩
  have hs : span K (range σ) = ⊤ := by
    apply map_injective_of_injective (f := A.toSubmodule.subtype) Subtype.val_injective
    rw [map_span, ← range_comp, Submodule.map_top, range_subtype]
    exact ((Algebra.adjoin_eq_span K _).trans (by rw [Submonoid.closure_eq]; rfl)).symm
  let t : A →ₗ[K] K :=
    (h.ev 1).comp ((LinearMap.applyₗ h.vec).comp A.val.toLinearMap)
  have ht (g : G) : t (σ g) = f g := h.ev_one_ρ_vec g
  have mt := central_span σ hs t (by simpa only [ht])
  refine (exists_of_algebra σ hs t
    (by simpa only [ht]) mt (fun y hy => ?nondeg) (by simpa only [ht]) (by simpa only [ht])).elim ?finish
  case finish => exact fun R ⟨_,_,hR⟩ => ⟨R, funext fun g => (hR g).trans (ht g)⟩
  · apply Subtype.ext
    refine LinearMap.ext fun v => ?_
    change y.val v = 0
    have hv : v ∈ span K (range fun g => X.ρ g h.vec) := h.span_vec.ge trivial
    induction hv using span_induction with
    | mem _ hv =>
      obtain ⟨g, rfl⟩ := hv
      apply Subtype.ext
      funext x
      have hx : t ((σ x * y) * σ g) = 0 := by rw [mt, ← mul_assoc, hy]
      change _ = (0 : K)
      rw [mul_assoc] at hx
      change (y.val (X.ρ g h.vec)).val (1 * x) = 0 at hx
      rwa [one_mul] at hx
    | zero => rw [map_zero]
    | add _ _ _ _ e e' => rw [map_add, e, e', add_zero]
    | smul _ _ _ e => rw [map_smul, e, smul_zero]

end OAI.NumberTheory.Langlands.WeightMonodromy.Rows

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rows

open ArithmeticGeometry.Langlands

open Filter

variable {p : ℕ} [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {f : G → QpBar p}
  (σ : AlgClosure ℚ →+* QpBar p)

private theorem values_descend (h : FiniteTranslates f) (hc : Continuous f) :
    ∀ᶠ E : LField in atTop, ∀ (v : FinPlace E) (τ : PEmbedding p v.Comp),
      pEmbeddingRes ⟨v, τ⟩ = σ.comp E.emb → ∀ g, f g ∈ range τ.val := by
  let b := finBasis (QpBar p) (translateRep h)
  obtain ⟨L, _, hL⟩ := (h.isContinuous_iff.mpr hc).exists_finite_matrix ℚ_[p] b
  obtain ⟨y, _, hy⟩ := QpBar.exists_adjoin_of_dense L dense_univ
  filter_upwards [QpBar.eventually_mem_range σ y,
    eventually_all.mpr (fun i => QpBar.eventually_mem_range σ (b.repr h.vec i)),
    eventually_all.mpr (fun i => QpBar.eventually_mem_range σ (h.ev 1 (b i)))]
    with E hye hv he v τ hτ g
  rw [← h.ev_one_ρ_vec, ← b.sum_repr h.vec, map_sum, map_sum]
  refine τ.val.fieldRange.sum_mem (fun j _ => ?_)
  rw [map_smul,map_smul, smul_eq_mul]
  refine τ.val.fieldRange.mul_mem (hv j v τ hτ) ?_
  rw [← b.sum_repr ((translateRep h).ρ g (b j)),map_sum]
  refine τ.val.fieldRange.sum_mem (fun i _ => ?_)
  rw [map_smul,smul_eq_mul, ← LinearMap.toMatrix_apply]
  exact τ.val.fieldRange.mul_mem
    (QpBar.adjoin_subset_range τ.property (hye v τ hτ) (hy (hL g i j))) (he i v τ hτ)

/-- Rows for a central continuous function of finite translate rank, over
all sufficiently large located fields. Allows prescribed scale subject
to one norm condition. For translation isomorphism use
`Rows.map_iso_translateRep`. -/
public theorem eventually_translate
    (h : FiniteTranslates f) (hc : Continuous f)
    (hm : ∀ x y, f (x * y) = f (y * x)) (hn : f ≠ 0) :
    ∀ᶠ E : LField in atTop, ∀ (v : FinPlace E) (τ : PEmbedding p v.Comp),
      pEmbeddingRes ⟨v, τ⟩ = σ.comp E.emb →
      ∃ z : v.Comp, z ≠ 0 ∧ ∀ γ : v.Comp, ‖γ‖ = ‖z‖ →
        ∃ R : Rows G v.Comp, ∀ g, τ.val (R.coeff g) = τ.val γ * f g := by
  filter_upwards [values_descend σ h hc] with E hE v τ hτ
  choose u hu using hE v τ hτ
  have he : τ.val ∘ u = f := funext hu
  have uc : Continuous u := by
    rwa [τ.property.isEmbedding.isInducing.continuous_iff, he]
  have uf : FiniteTranslates u := by rwa [← finiteTranslates_map τ.val, he]
  have um (x y) : u (x * y) = u (y * x) := by
    apply τ.val.injective
    rw [hu, hu, hm]
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty uc.norm.continuousOn
  have mx g : ‖u g‖ ≤ ‖u a‖ := ha (mem_univ _)
  have hp : 0 < ‖u a‖ := by
    by_contra! hn'
    exact hn (funext fun g => by
      rw [← hu, norm_le_zero_iff.mp ((mx g).trans hn'), map_zero, Pi.zero_apply])
  refine ⟨(u a)⁻¹, inv_ne_zero (norm_pos_iff.mp hp), fun γ hγ => ?_⟩
  rw [norm_inv] at hγ
  refine (exists_translate (uf.smul γ) (uc.const_mul γ)
    (fun x y => congrArg (γ * ·) (um x y)) ?_ ⟨a, ?_⟩).imp ?_
  · intro g
    rw [Pi.smul_apply, smul_eq_mul,norm_mul, hγ,inv_mul_le_iff₀ hp, mul_one]
    exact mx _
  · rw [Pi.smul_apply, smul_eq_mul,norm_mul,hγ,inv_mul_cancel₀ hp.ne']
  · intro R hR g
    rw [hR, Pi.smul_apply, smul_eq_mul, map_mul, hu]

end OAI.NumberTheory.Langlands.WeightMonodromy.Rows
