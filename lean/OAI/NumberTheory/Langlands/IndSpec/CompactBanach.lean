module

public import OAI.NumberTheory.Langlands.IndSpec.CompactAPI
public import Mathlib.Topology.ContinuousMap.Compact

import OAI.NumberTheory.Langlands.Continuity
import OAI.NumberTheory.Langlands.HilbRepIntegral
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Induction on continuous sections

Geometric hypotheses for induction, norm in the compact model, Banach
space model via restriction to K. Also compact convolution: a continuous
kernel on K maps Hilbert vectors to continuous sections.
-/

@[expose] public section

noncomputable section

open OAI.MeasureTheory.Langlands

/-! ## Geometric hypotheses and gluing -/

namespace OAI.NumberTheory.Langlands.IndSpec

open Topology

variable {G P M : Type} [Group G] [Group P] [Group M]
  (s : IndSpec G P M)

/-- Compact part of P. -/
def H : Subgroup P := s.K.comap s.emb

def incl : s.H →* s.K :=
  (s.emb.comp s.H.subtype).codRestrict s.K (fun h => h.property)

lemma coe_incl (h : s.H) : s.incl h = (s.emb h : G) := rfl

variable [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace M]

structure Geometry : Prop where
  emb : IsClosedEmbedding s.emb
  proj : Continuous s.proj
  half : Continuous s.half
  half_pos (p : P) : 0 < s.half p
  compact : CompactSpace s.K
  factorization (g : G) : ∃ (p : P) (k : s.K), g = s.emb p * k

omit [TopologicalSpace P] [TopologicalSpace M] in
/-- The hypothesis of correct normalization. -/
def HasShift : Prop :=
  ∀ ⦃f : G → ℂ⦄, Continuous f →
    (∀ p x, f (s.emb p * x) = (s.half p : ℂ) ^ 2 * f x) → ∀ g,
    s.kMean (fun x => f (x * g)) = s.kMean f

namespace Geometry

variable {s} (d : s.Geometry)

include d

lemma isCompact : IsCompact (s.K : Set G) := isCompact_iff_compactSpace.mpr d.compact

lemma compact_H : CompactSpace s.H :=
  isCompact_iff_compactSpace.mp (d.emb.isCompact_preimage d.isCompact)

lemma continuous_incl : Continuous s.incl :=
  (d.emb.continuous.comp continuous_subtype_val).subtype_mk _

lemma half_H (h : s.H) : s.half h = 1 := by
  let := d.compact_H
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := s.H))
    (d.half.comp continuous_subtype_val).continuousOn
  have le (y : s.H) : s.half y ≤ 1 := by
    apply le_of_mul_le_mul_left _ (d.half_pos x)
    rw [mul_one, ← map_mul]
    exact hx (Set.mem_univ (x * y))
  refine (le h).antisymm ?_
  simpa [(d.half_pos h).ne'] using mul_le_mul_of_nonneg_left (le h⁻¹) (d.half_pos h).le

variable [IsTopologicalGroup G]

lemma quotientMap : IsQuotientMap (fun x : P × s.K => s.emb x.1 * x.2) := by
  let e : G × s.K ≃ₜ G × s.K :=
    { toFun := fun x => (x.1 * x.2, x.2)
      invFun := fun x => (x.1 / x.2, x.2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  let := d.compact
  have i := e.isClosedEmbedding.comp (d.emb.prodMap IsClosedEmbedding.id)
  apply (isClosedMap_fst_of_compactSpace.comp i.isClosedMap).isQuotientMap
  · exact continuous_fst.comp i.continuous
  · intro g
    obtain ⟨p, k, rfl⟩ := d.factorization g
    exact ⟨(p,k), rfl⟩

lemma glue {E : Type*} [TopologicalSpace E] (F : P → s.K → E)
    (hc : Continuous (fun x : P × s.K => F x.1 x.2))
    (hr : ∀ (p : P) (h : s.H) (k : s.K), F (p * h) k = F p (s.incl h * k)) :
    ∃ f : G → E, Continuous f ∧ ∀ p (k : s.K), f (s.emb p * k) = F p k := by
  have unique (p q : P) (k l : s.K) (e : s.emb p * k = s.emb q * l) : F p k = F q l := by
    have eq : s.emb (q⁻¹ * p) * k = l := by
      rwa [map_mul, map_inv, mul_assoc, inv_mul_eq_iff_eq_mul]
    let h : s.H := ⟨q⁻¹ * p, show s.emb (q⁻¹ * p) ∈ s.K by
      rw [← eq_div_iff_mul_eq'] at eq
      exact eq.symm ▸ s.K.div_mem l.property k.property⟩
    have qm : q * h = p := mul_inv_cancel_left ..
    rw [← qm, hr, show s.incl h * k = l from Subtype.ext eq]
  choose p k h using d.factorization
  let f g := F (p g) (k g)
  have hf q (l : s.K) : f (s.emb q * l) = F q l := unique _ _ _ _ (h _).symm
  exact ⟨f, d.quotientMap.continuous_iff.mpr (hc.congr fun _ => (hf _ _).symm), hf⟩

end Geometry
end OAI.NumberTheory.Langlands.IndSpec

/-! ## Norm in a compact model -/

namespace OAI.NumberTheory.Langlands.IndSpec

open _root_.MeasureTheory
open scoped InnerProductSpace

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalGroup G]
  {s : IndSpec G P M} {τ : HilbRep M}

variable [CompactSpace s.K] [MeasurableSpace s.K] [BorelSpace s.K]

omit [TopologicalSpace M] in
lemma integrable_k {E : Type*} [NormedAddCommGroup E] {φ : s.K → E}
    (h : Continuous φ) : Integrable φ (haarProb s.K) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integrable_inner (f g : s.sections τ) :
    Integrable (fun k : s.K => ⟪f.val k, g.val k⟫_ℂ) (haarProb s.K) :=
  integrable_k ((f.property.1.inner g.property.1).comp continuous_subtype_val)

lemma re_inner_integral (f : s.sections τ) :
    RCLike.re (∫ k : s.K, ⟪f.val k, f.val k⟫_ℂ ∂haarProb s.K) =
      ∫ k : s.K, ‖f.val k‖ ^ 2 ∂haarProb s.K := by
  rw [← integral_re (integrable_inner f f)]
  simp_rw [inner_self_eq_norm_sq]

namespace CompactModel

variable {π : HilbRep G} {j : s.sections τ →ₗ[ℂ] π} (h : s.CompactModel τ π j)
include h

lemma norm_sq (f : s.sections τ) :
    ‖j f‖ ^ 2 = ∫ k : s.K, ‖f.val k‖ ^ 2 ∂haarProb s.K := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h.inner_eq, kMean_eq, re_inner_integral]

omit [MeasurableSpace s.K] [BorelSpace s.K] in
lemma injective (hpk : ∀ x : G, ∃ (p : P) (k : s.K), x = s.emb p * k) :
    Function.Injective j := by
  let := borel s.K
  have : BorelSpace s.K := ⟨rfl⟩
  apply (injective_iff_map_eq_zero j).2
  intro f hf
  ext x
  obtain ⟨p, k, rfl⟩ := hpk x
  have he : f.val k = 0 := by
    by_contra hn
    have c : Continuous (fun k : s.K => ‖f.val k‖ ^ 2) :=
      (f.property.1.comp continuous_subtype_val).norm.pow 2
    have pos := integral_pos_of_integrable_nonneg_nonzero (x := k) c
      (integrable_k c) (fun k => sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
    simp [← h.norm_sq, hf] at pos
  rw [f.property.2, he, map_zero, smul_zero]
  rfl

omit [MeasurableSpace s.K] [BorelSpace s.K] in
lemma norm_le (f : s.sections τ) {C : ℝ} (hb : ∀ k : s.K, ‖f.val k‖ ≤ C) : ‖j f‖ ≤ C := by
  let := borel s.K
  have : BorelSpace s.K := ⟨rfl⟩
  apply le_of_sq_le_sq _ ((norm_nonneg _).trans (hb 1))
  rw [h.norm_sq]
  have c : Continuous (fun k : s.K => ‖f.val k‖ ^ 2) :=
    (f.property.1.comp continuous_subtype_val).norm.pow 2
  simpa using integral_mono (integrable_k c) (integrable_const (C ^ 2))
    (fun k => pow_le_pow_left₀ (norm_nonneg _) (hb k) 2)

/-- L¹ norm bounded by L² norm. -/
lemma integral_norm_le (f : s.sections τ) :
    (∫ k : s.K, ‖f.val k‖ ∂haarProb s.K) ≤ ‖j f‖ := by
  let I := ∫ k : s.K, ‖f.val k‖ ∂haarProb s.K
  have c : Continuous (fun k : s.K => ‖f.val k‖) :=
    (f.property.1.comp continuous_subtype_val).norm
  have c2 : Continuous (fun k : s.K => ‖f.val k‖ ^ 2) := c.pow 2
  have l := integral_mono ((integrable_k c).const_mul (2 * I))
    ((integrable_k c2).add (integrable_const (I ^ 2)))
    (fun k => by dsimp; linarith [sq_nonneg (‖f.val k‖ - I)])
  simp only [Pi.add_apply] at l
  rw [integral_add (integrable_k c2) (integrable_const _), integral_const_mul,
    ← h.norm_sq, integral_const] at l
  simp only [probReal_univ, one_smul] at l
  apply le_of_sq_le_sq _ (norm_nonneg _)
  unfold I at l
  linarith

end CompactModel
end OAI.NumberTheory.Langlands.IndSpec

/-! ## Banach section model -/

namespace OAI.NumberTheory.Langlands.IndSpec

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M]
  (s : IndSpec G P M) (τ : HilbRep M)

/-- Restriction of sections to K. -/
def restr : s.sections τ →ₗ[ℂ] C(s.K, τ) where
  toFun f := ⟨fun k => f.val k, f.property.1.comp continuous_subtype_val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Banach space model via restriction of sections to K. -/
def onK : Submodule ℂ C(s.K, τ) := LinearMap.range (s.restr τ)

/-- Equivariance condition on K. -/
def TransformsK (f : s.K → τ) : Prop :=
  ∀ (h : s.H) (k : s.K), f (s.incl h * k) = τ.ρ (s.proj h) (f k)

namespace Geometry

variable {s τ} [TopologicalSpace P] (d : s.Geometry)

include d

lemma transformsK_restr (f : s.sections τ) : s.TransformsK τ (s.restr τ f) := by
  intro h k
  change f.val (s.emb h * k) = _
  rw [f.property.2, d.half_H, Complex.ofReal_one, one_smul]
  rfl

variable [IsTopologicalGroup G] [WeaklyLocallyCompactSpace M]

/-- Construct a section from data on K. -/
lemma of_K {F : s.K → τ} (hc : Continuous F) (ht : s.TransformsK τ F) :
    ∃ f : s.sections τ, ∀ k : s.K, f.val k = F k := by
  obtain ⟨f, cf, ef⟩ := d.glue (fun p k => (s.half p : ℂ) • τ.ρ (s.proj p) (F k))
    ((Complex.continuous_ofReal.comp (d.half.comp continuous_fst)).smul
      (τ.continuous_ρ_apply (d.proj.comp continuous_fst) (hc.comp continuous_snd)))
    (fun p h k => by rw [map_mul, map_mul, map_mul, d.half_H, mul_one, ht]; rfl)
  have tf (p : P) (g : G) :
      f (s.emb p * g) = (s.half p : ℂ) • τ.ρ (s.proj p) (f g) := by
    obtain ⟨q, k, rfl⟩ := d.factorization g
    rw [← mul_assoc, ← map_mul, ef, ef, map_mul, map_mul, map_mul, Complex.ofReal_mul,
      mul_smul, map_smul]
    rfl
  exact ⟨⟨f, cf, tf⟩, fun k => by simpa using ef 1 k⟩

lemma mem_onK (F : C(s.K, τ)) : F ∈ s.onK τ ↔ s.TransformsK τ F := by
  constructor
  · rintro ⟨f, rfl⟩; exact d.transformsK_restr f
  · intro ht
    obtain ⟨f, ef⟩ := d.of_K F.continuous ht
    exact ⟨f, ContinuousMap.ext ef⟩

variable (τ)

lemma isClosed_onK : IsClosed (s.onK τ : Set C(s.K, τ)) := by
  change IsClosed {f | f ∈ s.onK τ}
  simp only [d.mem_onK, TransformsK, Set.ofPred_forall]
  refine isClosed_iInter fun h => isClosed_iInter fun k => ?_
  exact isClosed_eq (continuous_eval_const _)
    ((τ.ρ _).continuous.comp (continuous_eval_const _))

lemma complete_onK : CompleteSpace (s.onK τ) := by
  let := d.compact
  exact (d.isClosed_onK τ).completeSpace_coe

end Geometry

section Equiv

variable [s.CompactSound]

lemma restr_injective : Function.Injective (s.restr τ) := by
  intro f g h
  ext x
  obtain ⟨p, k, rfl⟩ := s.factorization x
  have e : f.val k = g.val k := congrArg (fun φ : C(s.K, τ) => φ k) h
  rw [f.property.2, g.property.2, e]

def restrEquiv : s.sections τ ≃ₗ[ℂ] s.onK τ :=
  LinearEquiv.ofInjective _ (s.restr_injective τ)

lemma restrEquiv_apply (f : s.sections τ) (k : s.K) :
    (s.restrEquiv τ f).val k = f.val k := rfl

lemma restrEquiv_symm_apply (F : s.onK τ) (k : s.K) :
    ((s.restrEquiv τ).symm F).val k = F.val k := by
  rw [← restrEquiv_apply, LinearEquiv.apply_symm_apply]

variable [IsTopologicalGroup G]

/-- Inclusion of the Banach space of continuous sections to the induced Hilbert space. -/
def encodeK : s.onK τ →L[ℂ] s.ind τ :=
  letI := s.compact
  ((s.encode τ).comp (s.restrEquiv τ).symm.toLinearMap).mkContinuous 1 (fun F => by
    rw [one_mul]
    apply (s.compactModel τ).norm_le
    intro k
    change ‖((s.restrEquiv τ).symm F).val k‖ ≤ _
    rw [restrEquiv_symm_apply]
    exact F.val.norm_coe_le_norm k)

lemma encodeK_restrEquiv (f : s.sections τ) :
    s.encodeK τ (s.restrEquiv τ f) = s.encode τ f :=
  congrArg (s.encode τ) ((s.restrEquiv τ).symm_apply_apply f)

lemma encodeK_injective : Function.Injective (s.encodeK τ) :=
  (s.encode_injective τ).comp (s.restrEquiv τ).symm.injective

lemma encodeK_dense : DenseRange (s.encodeK τ) :=
  (s.compactModel τ).dense.mono (by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, s.encodeK_restrEquiv τ f⟩)


lemma continuous_restr_shift (f : s.sections τ) :
    Continuous (fun g => s.restrEquiv τ (s.shift τ g f)) := by
  let F : C(G, C(s.K, τ)) := ContinuousMap.curry
    ⟨fun z => f.val (z.2 * z.1), f.property.1.comp
      ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)⟩
  exact Topology.IsInducing.subtypeVal.continuous_iff.mpr F.continuous

end Equiv

def kEval (k : s.K) : s.onK τ →L[ℂ] τ where
  toFun F := F.val k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_eval_const k).comp continuous_subtype_val

lemma kEval_apply (k : s.K) (F : s.onK τ) : s.kEval τ k F = F.val k := rfl

end OAI.NumberTheory.Langlands.IndSpec

/-! ## Compact convolution -/

namespace OAI.NumberTheory.Langlands.IndSpec

open _root_.MeasureTheory

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalGroup G]
  {s : IndSpec G P M} [s.CompactSound] (τ : HilbRep M)
  [CompactSpace s.K] [MeasurableSpace s.K] [BorelSpace s.K]

/-- For continuous sections, compact convolution lifts, with bound. -/
private lemma conv_onK (ψ : C(s.K, ℂ)) [CompleteSpace (s.onK τ)] (f : s.sections τ) :
    ∃ F : s.onK τ, ‖F‖ ≤ ‖ψ‖ * ‖s.encode τ f‖ ∧
      s.encodeK τ F =
        ∫ x : s.K, ψ x • (s.ind τ).ρ x (s.encode τ f) ∂haarProb s.K := by
  let v (x : s.K) := ψ x • s.restrEquiv τ (s.shift τ x f)
  have i := integrable_k (s := s) (φ := v) (ψ.continuous.smul
    ((s.continuous_restr_shift τ f).comp continuous_subtype_val))
  refine ⟨∫ x : s.K, v x ∂haarProb s.K, ?_, ?_⟩
  · apply (ContinuousMap.norm_le_of_nonempty _).mpr
    intro k
    change ‖s.kEval τ k _‖ ≤ _
    rw [← (s.kEval τ k).integral_comp_comm i]
    calc
      _ ≤ ‖ψ‖ * ∫ x : s.K, ‖f.val (k * x : s.K)‖ ∂haarProb s.K := by
        rw [← integral_const_mul]
        apply norm_integral_le_of_norm_le
        · exact integrable_k (continuous_const.mul ((f.property.1.comp
            (continuous_subtype_val.comp (continuous_const.mul continuous_id))).norm))
        · exact Filter.Eventually.of_forall fun x => by
            change ‖ψ x • f.val (k * x : s.K)‖ ≤ _
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm x) (norm_nonneg _)
      _ ≤ _ := by
        rw [integral_mul_left_eq_self (fun x : s.K => ‖f.val x‖)]
        exact mul_le_mul_of_nonneg_left ((s.compactModel τ).integral_norm_le f)
          (norm_nonneg _)
  · rw [← (s.encodeK τ).integral_comp_comm i]
    simp only [v, map_smul, encodeK_restrEquiv, encode_shift]

lemma conv_lift [CompleteSpace (s.onK τ)] {ψ : s.K → ℂ} (hψ : Continuous ψ) :
    ∃ T : s.ind τ →L[ℂ] s.onK τ, ∀ v, s.encodeK τ (T v) =
      ∫ x : s.K, ψ x • (s.ind τ).ρ x v ∂haarProb s.K := by
  let Φ (x : s.K) := ψ x • (s.ind τ).ρ x
  let B := pointInt (haarProb s.K) Φ
  have e v : B v = ∫ x : s.K, ψ x • (s.ind τ).ρ x v ∂haarProb s.K :=
    pointInt_apply (T := Φ) (fun w =>
      integrable_k (hψ.smul (((s.ind τ).continuous_ρ w).comp continuous_subtype_val))) v
  let ψ' : C(s.K, ℂ) := ⟨ψ, hψ⟩
  choose F hn h using conv_onK τ ψ'
  have hf (f : s.sections τ) : s.encodeK τ (F f) = B (s.encode τ f) :=
    (h f).trans (e _).symm
  let T₀ : s.sections τ →ₗ[ℂ] s.onK τ :=
    { toFun := F
      map_add' := fun f g => s.encodeK_injective τ (by simp only [map_add, hf])
      map_smul' := fun c f => s.encodeK_injective τ (by
        simp only [map_smul, hf, RingHom.id_apply]) }
  let T := T₀.extendOfNorm (s.encode τ)
  refine ⟨T, fun v => ?_⟩
  rw [← e]
  refine (s.compactModel τ).dense.induction_on v
    (isClosed_eq ((s.encodeK τ).continuous.comp T.continuous) B.continuous) fun f => ?_
  have : T (s.encode τ f) = T₀ f :=
    LinearMap.extendOfNorm_eq (s.compactModel τ).dense ⟨‖ψ'‖, hn⟩ f
  rw [this]
  exact hf f

end OAI.NumberTheory.Langlands.IndSpec
