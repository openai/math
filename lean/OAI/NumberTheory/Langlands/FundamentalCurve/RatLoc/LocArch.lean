module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RatLoc
public import OAI.NumberTheory.Langlands.LFieldConjugations
public import OAI.NumberTheory.Langlands.TimeGroup.ArchLemmas
public import OAI.NumberTheory.Langlands.LocalWeil.LocalBasic
public import OAI.NumberTheory.Langlands.ArchGalois
public import Mathlib.MeasureTheory.Measure.Support
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
import OAI.NumberTheory.Langlands.PlacesGalois
import OAI.NumberTheory.Langlands.MotionProjection

/-! Matching at infinity. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RatLoc

open Langlands

open Langlands.LocalWeil _root_.NumberField Langlands.TimeGroup _root_.MeasureTheory

variable {p : InfinitePlace ℚ} (g : ClosureHom ℚ p.Comp) (F : GField)

@[expose] def c := F.proj (g.galMap (AbsGal.archConj _))

theorem conj : ∃ w : InfinitePlace F, place g F = w ∧
    ComplexEmbedding.IsConj w.embedding (c g F) := by
  have hr : absDegree p.Comp = 1 := by
    apply absDegree_eq_one_of_dense
    change DenseRange (Rat.castHom _)
    rw [Subsingleton.elim (Rat.castHom _) g.base]
    exact dense g
  let φ := (archAlgEquiv p.Comp).toRingHom.comp (emb g F)
  have h : ComplexEmbedding.IsConj φ (c g F) := RingHom.ext fun x => by
    change starRingEnd ℂ (archAlgEquiv _ (emb g F x)) =
      archAlgEquiv _ (emb g F (c g F x))
    rw [c, emb_proj, AbsGal.archAlgEquiv_archConj hr]
  refine ⟨.mk φ, Place.ext fun x => ?_, ?_⟩
  · rw [place, Place.abv_ofEmb]
    exact (norm_archAlgEquiv ..).symm
  · rcases InfinitePlace.embedding_mk_eq φ with e|e
    · exact e.symm ▸ h
    rw [e]
    exact RingHom.ext fun x => congrArg star (RingHom.congr_fun h x)

theorem c_twist (σ) : c (twist g σ) F = F.proj σ * c g F * (F.proj σ)⁻¹ := by
  rw [c, twist, ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply, inv_inv,
    map_mul,map_mul,map_inv,c]

theorem exists_conj (p : InfinitePlace ℚ) (v : ∀ F : GField, F.G)
    (mem : ∀ F : GField, v F ∈ conjugations F)
    (res : ∀ {F E} (h : F ≤ E), GField.res h (v E) = v F) :
    ∃ g : ClosureHom ℚ p.Comp, ∀ F, c g F = v F := by
  let S (F : GField) := {σ | c (twist p.toPlace.loc σ) F = v F}
  suffices ∃ σ, ∀ F, σ ∈ S F from let ⟨_,h⟩ := this; ⟨_,h⟩
  apply tighten
  · intro F
    simp only [S, c_twist]
    exact (({k | k * c p.toPlace.loc F * k⁻¹ = v F}).toFinite.isClosed).preimage F.continuous_proj
  · intro F
    obtain ⟨_,-,h⟩ := conj p.toPlace.loc F
    obtain ⟨k,hk⟩ := conjugations_isConj ⟨_,h⟩ (mem F)
    obtain ⟨σ,rfl⟩ := F.surjective_proj k
    exact ⟨σ,(c_twist ..).trans hk⟩
  · intro F E h σ he
    change c _ F = v F
    rw [← res h, ← show c _ E = v E from he, c, c, GField.res_proj]


theorem arch_support (t σ) :
    (t,σ) ∈ insert 1 (archLambda (c g F)).support ↔
    ∃ w, ntime _ w = t ∧ F.proj (g.galMap (toGalois _ w)) = σ := by
  have h : (archLambda (c g F)).support ⊆ {z | z.2 = 1 ∨ z.2 = c g F} :=
    Measure.support_subset_of_isClosed
      ((isClosed_eq continuous_snd continuous_const).union (isClosed_eq continuous_snd continuous_const))
      (archLambda_ae _)
  constructor
  · intro hz
    obtain h|h : σ = 1 ∨ σ = c g F := hz.elim (fun e => .inl (Prod.mk.inj e).2) (fun e => h e)
    · obtain ⟨w,hw,ht⟩ := exists_toGalois_ntime_arch (1 : AbsGal p.Comp) t
      exact ⟨w, ht, by rw [hw,map_one,map_one,h]⟩
    · obtain ⟨w,hw,ht⟩ := exists_toGalois_ntime_arch (AbsGal.archConj p.Comp) t
      exact ⟨w, ht, by rw [hw,h,c]⟩
  · rintro ⟨w,-,rfl⟩
    right
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨_,hs,ho,hz⟩ := mem_nhds_iff.mp hU
    refine (archLambda_pos _ ho hz ?_).trans_le (measure_mono hs)
    rcases AbsGal.eq_one_or_archConj (toGalois _ w) with e|e
    · left; rw [e,map_one,map_one]
    · right; rw [e,c]

end OAI.NumberTheory.Langlands.FundamentalCurve.RatLoc
