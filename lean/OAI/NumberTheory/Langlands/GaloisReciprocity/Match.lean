module

public import OAI.NumberTheory.Langlands.LocalWeil.ArchTime
public import OAI.NumberTheory.Langlands.FRep.Geometry
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stages
public import OAI.NumberTheory.Langlands.GaloisReciprocity.HodgeBlock.Arch
import OAI.NumberTheory.Langlands.ArchBlocks
import OAI.NumberTheory.Langlands.Param.ArchWeights
import OAI.NumberTheory.Langlands.SignTrace
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch

/-!
# Archimedean dictionaries
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Langlands

open HodgeBlock _root_.NumberField Langlands.NumberField Langlands.GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  [PeriodRings] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}
  {P : Param (ZF K e)} {w : ℤ} (v : InfinitePlace F)

omit [PeriodRings] in
private theorem atJ_sum :
    ((P.locInf v).archBlocks.map atJ).sum = (P.locInf v).char (LocalWeil.j v.Comp) := by
  have ha : atJ = fun b : ArchBlock => b.jChar 1 := by
    funext b
    cases b <;> simp [atJ, ArchBlock.jChar, ArchBlock.complexChar, ArchBlock.weights,
      ArchBlock.weightChar]
  rw [ha, ← Param.char_arch_neg, map_one, one_mul]

private theorem weights_ht (ha : Angles ι X P w) :
    ((P.locInf v).weights (archEmb v.Comp)) = (X.archHT ι v).map (angle w) := by
  rw [← Param.archWeights_comp _ _ _ (isometry_archEmb _)]
  exact ha.at_embedding _

omit [PeriodRings] in
theorem Signs.char_galConj (hs : Signs ι X P w) (hd : P.dim = X.dim) :
    ι (X.char v.galConj) =
      (if absDegree v.Comp = 1 then Complex.I ^ w else 1) *
        (P.locInf v).char (LocalWeil.j v.Comp) := by
  rw [v.absDegree_comp, InfinitePlace.mult]
  split
  next hv =>
    rw [ite_eq_left rfl]
    simpa [Param.jTrace, jTraceOf, hv, InfinitePlace.galConj] using hs v hv
  next hv =>
    have hdg : absDegree v.Comp = 2 := by
      rw [v.absDegree_comp, InfinitePlace.mult, ite_eq_right hv]
    rw [v.galConj_of_complex hdg, LocalWeil.j_of_complex hdg]
    simp [Param.locInf, hd]

/-- Decoding archimedean blocks from matches of weights and signs. -/
theorem hodge_present (ha : Angles ι X P w) (hs : Signs ι X P w)
    (hd : P.dim = X.dim) :
    Presents (X.hodgeBlocks ι w v) (absDegree v.Comp) w (X.archHT ι v) (X.plusDim v) ∧
    (X.hodgeBlocks ι w v).map arch = (P.locInf v).archBlocks := by
  have ha' := weights_ht v ha
  have hc : (X.archHT ι v).card = X.dim := by
    simpa [Param.locInf, hd] using congrArg Multiset.card ha'.symm
  have hs' :
      signCorrection (absDegree v.Comp) w * ((P.locInf v).archBlocks.map atJ).sum =
        2 * (X.plusDim v : ℂ) - (X.archHT ι v).card := by
    rw [atJ_sum, signCorrection, ← hs.char_galConj v hd, hc, FRep.char_galConj,
      ← X.plus_add_minus v, map_sub, map_natCast, map_natCast, Nat.cast_add]
    ring
  rw [Param.weights_archEmb] at ha'
  obtain ⟨l,hl,h⟩ := exists_presentation
    (fun _ hb => Param.degree_of_mem_archBlocks hb) ha' hs'
  rw [FRep.hodgeBlocks, hl.decode_eq]
  exact ⟨hl,h⟩

theorem hodge_shifts (ha : Angles ι X P w) (hs : Signs ι X P w)
    (hd : P.dim = X.dim) :
    (X.hodgeShifts ι w v).map Int.cast = (P.locInf v).shifts := by
  rw [Param.shifts, ← (hodge_present v ha hs hd).2]
  simp [FRep.hodgeShifts, Multiset.bind_map, Multiset.map_bind, shifts_arch]

open _root_.NumberField.InfinitePlace Langlands.NumberField.InfinitePlace

private noncomputable def orient (v : InfinitePlace F) : F →+* ℂ :=
  (archEmb v.Comp).comp (algebraMap F _)

open Classical in
omit [PeriodRings] in
private theorem sum_orient {M : Type} [AddCommMonoid M]
    (f : (F →+* ℂ) → M) :
    ∑ σ ∈ Finset.univ with InfinitePlace.mk σ = v, f σ =
      f (orient v) + if absDegree v.Comp = 2 then f (ComplexEmbedding.conjugate (orient v)) else 0 := by
  let σ := orient v
  have hm : InfinitePlace.mk σ = v := by
    ext x
    change ‖archEmb v.Comp (algebraMap F _ x)‖ = _
    rw [(isometry_archEmb _).norm_map_of_map_zero (map_zero _), Place.norm_algebraMap]
    rfl
  have hr : v.IsReal ↔ ComplexEmbedding.conjugate σ = σ :=
    ((congrArg IsReal hm.symm).to_iff.trans isReal_mk_iff).trans ComplexEmbedding.isReal_iff
  have hf : Finset.univ.filter (fun τ => InfinitePlace.mk τ = v) =
      {σ, ComplexEmbedding.conjugate σ} := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rw [eq_comm, ← hm, mk_eq_iff]
    exact or_congr eq_comm eq_comm
  rw [hf, v.absDegree_comp, mult]
  split
  next hv => rw [hr.mp hv]; simp [σ]
  next hv => rw [ite_eq_left rfl, Finset.sum_pair (Ne.symm (hr.not.mp hv))]


private theorem archHT_conj (ha : Angles ι X P w) :
    X.ht (ι.symm.toRingHom.comp (ComplexEmbedding.conjugate (orient v))) =
      (X.archHT ι v).map (fun a => -w-a) := by
  let g := (starRingEnd ℂ).comp (archEmb v.Comp)
  have hg : Isometry g := star_isometry.comp (isometry_archEmb _)
  have t := ha.at_embedding (g.comp (algebraMap F _))
  rw [Param.archWeights_comp _ _ _ hg] at t
  apply Multiset.map_injective (angle_injective w)
  refine t.symm.trans ?_
  rw [Param.weights_conj_archEmb, weights_ht v ha, Multiset.map_map, Multiset.map_map]
  congr 1
  funext a
  simp [ArchBlock.flipWeight, angle]
  omega

theorem sum_ht (ha : Angles ι X P w) (hs : Signs ι X P w) (hd : P.dim = X.dim) :
    ∑ τ, X.ht τ = ∑ v, (X.hodgeBlocks ι w v).bind allLabels := by
  classical
  let e : (F →+* ℂ) ≃ (F →+* QpBar p) :=
    ⟨ι.symm.toRingHom.comp, ι.toRingHom.comp,
      fun σ => RingHom.ext fun x => ι.apply_symm_apply _,
      fun τ => RingHom.ext fun x => ι.symm_apply_apply _⟩
  rw [← Equiv.sum_comp e, ← Finset.univ.sum_fiberwise InfinitePlace.mk]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp := (hodge_present v ha hs hd).1
  rw [allLabels_bind _ _ _ hp.degree hp.weight, hp.labels, ← archHT_conj v ha]
  exact sum_orient v (fun σ => X.ht (e σ))

/-- Match shifts after dual and unit twist (Tate dagger). -/
theorem hodge_dagger_shifts (ha : Angles ι X P w) (hs : Signs ι X P w)
    (hd : P.dim = X.dim) :
    ((P.locInf v).dual.twist 1).shifts =
      (((X.hodgeBlocks ι w v).map HodgeBlock.dagger).bind shifts).map Int.cast := by
  rw [Param.shifts, Param.archBlocks_twist, Param.archBlocks_dual,
    ← (hodge_present v ha hs hd).2]
  simp only [Multiset.map_bind, Multiset.bind_map, ← arch_dagger, shifts_arch]

end OAI.NumberTheory.Langlands.GaloisReciprocity
