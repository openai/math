module

public import OAI.NumberTheory.Langlands.IndSpec.SmoothDefs
import OAI.NumberTheory.Langlands.IndSpec.CompactBanach
import OAI.NumberTheory.Langlands.HilbRep.Iso
import OAI.NumberTheory.Langlands.HilbRep.SmoothAction
import OAI.NumberTheory.Langlands.GNS
import OAI.NumberTheory.Langlands.HilbRep.Smoothing

/-!
# Induction in stages

Abstract result, in terms of a compatibility between the two
transformation laws and a splitting of the outer projection.
Allows changing inducing representation (e.g. for order-preserving
reindexing of the flattened Levi), and replacing the inner induced
representation by any isometrically isomorphic representation.

We identify continuous sections of the flattened induction with
a subspace of the two-stage induction. It is dense because it
includes smooth vectors.
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace OAI.NumberTheory.Langlands.IndSpec

variable {G M N N' P Q R : Type}
  [Group G] [Group M] [Group N] [Group N'] [Group P] [Group Q] [Group R]
  [TopologicalSpace G] [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace N']
  (s : IndSpec G P M) (t : IndSpec M Q N) (u : IndSpec G R N')
  {τ : HilbRep N} {τ' : HilbRep N'}
  (e : τ' ≃ₗᵢ[ℂ] τ) (j : M →* P)

/-- Compatibility hypotheses on outer, inner and flattened data. -/
public structure Stages : Prop where
  compact : u.K = s.K
  split (m : M) : s.proj (j m) = m
  kj (k : t.K) : s.emb (j k) ∈ s.K ∧ s.half (j k) = 1
  continuous_emb : Continuous (fun m => s.emb (j m))
  continuous_half : Continuous (fun m => s.half (j m))
  transforms (f : G → τ') : u.Transforms τ' f ↔ ∀ p q, s.proj p = t.emb q → ∀ g,
    e (f (s.emb p * g)) =
      (s.half p : ℂ) • (t.half q : ℂ) • τ.ρ (t.proj q) (e (f g))

namespace Stages

open MeasureTheory.Langlands

variable {s t u e j} (d : Stages s t u e j)


omit [TopologicalSpace G] [TopologicalSpace M] in
lemma nz (s : IndSpec G P M) (p : P) : (s.half p : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr ((Group.isUnit p).map s.half).ne_zero

include d
section
variable [IsTopologicalGroup G]

lemma cont_inner (f : u.sections τ') :
    Continuous (fun z : G × M =>
      (s.half (j z.2) : ℂ)⁻¹ • e (f.val (s.emb (j z.2) * z.1))) :=
  (((Complex.continuous_ofReal.comp d.continuous_half).comp continuous_snd).inv₀
    (fun _ => nz s _)).smul (e.continuous.comp
    (f.property.1.comp ((d.continuous_emb.comp continuous_snd).mul continuous_fst)))

def slice (f : u.sections τ') (g : G) : t.sections τ :=
  ⟨fun m => (s.half (j m) : ℂ)⁻¹ • e (f.val (s.emb (j m) * g)),
    (d.cont_inner f).comp (continuous_const.prodMk continuous_id),
    fun q m => by
      dsimp only
      rw [map_mul, map_mul, map_mul, mul_assoc,
        (d.transforms _).mp f.property.2 _ q (d.split _), Complex.ofReal_mul,
        mul_inv_rev, mul_smul, inv_smul_smul₀ (nz s _), map_smul, smul_comm]⟩

lemma slice_eq (f : u.sections τ') (g : G) (p : P) :
    e (f.val (s.emb p * g)) = (s.half p : ℂ) • (d.slice f g).val (s.proj p) := by
  let x := j (s.proj p)
  have h := (d.transforms _).mp f.property.2 (p * x⁻¹) 1
    (by simp [x, d.split]) (s.emb x * g)
  rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left, map_mul, map_inv,
    map_one, map_one, map_one, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_one, one_smul, mul_smul] at h
  exact h

variable [IsTopologicalGroup M]

lemma slice_emb (f : u.sections τ') (g : G) (p : P) :
    d.slice f (s.emb p * g) = (s.half p : ℂ) • t.shift τ (s.proj p) (d.slice f g) := by
  apply Subtype.ext
  funext m
  change (s.half (j m) : ℂ)⁻¹ • e (f.val (s.emb (j m) * (s.emb p * g))) = _
  rw [← mul_assoc, ← map_mul, d.slice_eq, map_mul, map_mul, d.split,
    Complex.ofReal_mul, mul_smul, inv_smul_smul₀ (nz s _)]
  rfl

end

variable [IsMatrixLie G] [IsMatrixLie M]
 {σ : HilbRep M} (L : t.ind τ ≃ₗᵢ[ℂ] σ)
 (hL : (t.ind τ).Intertwines σ L)

section
variable [t.CompactSound]

lemma continuous_slice_encode (f : u.sections τ') :
    Continuous (fun g => t.encode τ (d.slice f g)) := by
  simp_rw [← encodeK_restrEquiv]
  refine (t.encodeK τ).continuous.comp ?_
  have h : Continuous (fun g => (t.restrEquiv τ (d.slice f g)).val) :=
    (ContinuousMap.curry
      (⟨_, (d.cont_inner f).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩ :
          C(G × t.K, τ))).continuous
  exact h.subtype_mk _

def staged (f : u.sections τ') : s.sections σ :=
  ⟨fun g => L (t.encode τ (d.slice f g)),
    L.continuous.comp (d.continuous_slice_encode f),
    fun p g => by
      dsimp only
      rw [d.slice_emb, map_smul, encode_shift, map_smul, hL]⟩

lemma staged_shift (f : u.sections τ') (g) :
    d.staged L hL (u.shift τ' g f) = s.shift σ g (d.staged L hL f) := by
  refine Subtype.ext (funext fun x => ?_)
  have he : d.slice (u.shift τ' g f) x = d.slice f (x * g) :=
    Subtype.ext (funext fun m => by simp only [slice, shift_apply, mul_assoc])
  exact congrArg (fun z => L (t.encode τ z)) he

variable [s.CompactSound] [u.CompactSound]

lemma inner_staged (f f' : u.sections τ') :
    ⟪u.encode τ' f, u.encode τ' f'⟫_ℂ =
      ⟪s.encode σ (d.staged L hL f), s.encode σ (d.staged L hL f')⟫_ℂ := by
  rw [(u.compactModel τ').inner_eq, (s.compactModel σ).inner_eq,
    show u.kMean = s.kMean by funext φ; unfold kMean; rw [d.compact]]
  have := s.compact
  have := t.compact
  borelize (s.K : Type) (t.K : Type)
  have : SecondCountableTopology s.K :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  rw [kMean_eq, kMean_eq]
  simp_rw [staged, L.inner_map_map, (t.compactModel τ).inner_eq, t.kMean_eq]
  rw [integral_integral_swap]
  · have he (k : t.K) :
        (∫ x : s.K, ⟪(d.slice f x).val k, (d.slice f' x).val k⟫_ℂ ∂haarProb s.K) =
          ∫ x : s.K, ⟪f.val x, f'.val x⟫_ℂ ∂haarProb s.K := by
      simp only [slice, (d.kj k).2, Complex.ofReal_one, inv_one, one_smul, e.inner_map_map]
      exact integral_mul_left_eq_self (fun x : s.K => ⟪f.val x, f'.val x⟫_ℂ)
        ⟨_, (d.kj k).1⟩
    simp [he]
  · exact (((d.cont_inner f).inner (d.cont_inner f')).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).integrable_of_hasCompactSupport
          (.of_compactSpace _)

end

variable [IsMatrixLie N] [s.Sound] [t.Sound]

open HilbRep

lemma exists_staged (v : (s.ind σ).Smooth) :
    ∃ f, s.encode σ (d.staged L hL f) = v.val := by
  let E := (smoothIso L hL).symm
  let w g := E (s.eval σ ((s.ind σ).sρ g v))
  have cw : Continuous w :=
    E.continuous.comp ((s.eval σ).continuous.comp ((s.ind σ).continuous_sρ v))
  have hw (p : P) (g) : w (s.emb p * g) =
      (s.half p : ℂ) • (t.ind τ).sρ (s.proj p) (w g) := by
    dsimp only [w, E]
    rw [map_mul, mul_apply_eq_comp, s.eval_emb, map_smul, smoothIso_symm_sρ]
  let F g := e.symm ((t.eval τ (w g)).val)
  have eF g : e (F g) = (t.eval τ (w g)).val := e.apply_symm_apply _
  have cF : Continuous F :=
    e.symm.continuous.comp (τ.sVal.continuous.comp ((t.eval τ).continuous.comp cw))
  have hF : u.Transforms τ' F := by
    rw [d.transforms]
    intro p q h g
    rw [eF, eF, hw, h, map_smul, t.eval_emb]
    rfl
  let f : u.sections τ' := ⟨F, cF, hF⟩
  refine ⟨f, ?_⟩
  have hf g : d.slice f g = ⟨_, t.sect_mem τ (w g)⟩ := by
    refine Subtype.ext (funext fun m => ?_)
    change _ • e (F _) = t.sect τ (w g) m
    rw [eF, hw, d.split, map_smul]
    exact inv_smul_smul₀ (nz s _) _
  refine Eq.trans ?_ (s.encode_sect σ v)
  refine congrArg (s.encode σ) (Subtype.ext (funext fun g => ?_))
  change L (t.encode τ (d.slice f g)) = _
  rw [hf, encode_sect]
  exact L.apply_symm_apply (s.sect σ v g)

variable [IsMatrixLie N'] [u.Sound]

include hL

/-- Iso between flattened and staged, with the section formula. -/
public theorem exists_iso :
    ∃ E : u.ind τ' ≃ₗᵢ[ℂ] s.ind σ,
      (u.ind τ').Intertwines (s.ind σ) E ∧
      ∀ (v : (u.ind τ').Smooth) (w : (s.ind σ).Smooth), E v.val = w.val → ∀ g,
        ∃ f : t.sections τ, L (t.encode τ f) = s.sect σ w g ∧
          ∀ p, e (u.sect τ' v (s.emb p * g)) = (s.half p : ℂ) • f.val (s.proj p) := by
  obtain ⟨E, he, h⟩ := HilbRep.exists_iso_of_gram (u.encode τ')
    (fun f => s.encode σ (d.staged L hL f))
    ((u.compactModel τ').dense.mono Submodule.subset_span)
    ((s.ind σ).denseRange_sVal.mono <| Set.Subset.trans (by
      rintro _ ⟨v, rfl⟩; exact d.exists_staged L hL v) Submodule.subset_span)
    (d.inner_staged L hL)
    (fun g f => ⟨u.shift τ' g f, u.encode_shift .., by rw [staged_shift, encode_shift]⟩)
  refine ⟨E, he, fun v w hv g => ?_⟩
  let f : u.sections τ' := ⟨_, u.sect_mem τ' v⟩
  rw [s.sect_of_encode_of_isEval σ (s.isEval σ) (d.staged L hL f) w (by
    rw [← h, show u.encode τ' f = _ from u.encode_sect _ v, hv])]
  exact ⟨_, rfl, d.slice_eq f g⟩

end Stages
end OAI.NumberTheory.Langlands.IndSpec
