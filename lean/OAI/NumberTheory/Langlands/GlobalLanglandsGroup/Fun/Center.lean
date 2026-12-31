module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardAb.Ab
public import OAI.NumberTheory.Langlands.CompactBasic

import OAI.NumberTheory.Langlands.PeterWeylDual
import OAI.NumberTheory.Langlands.MotionRational
import OAI.NumberTheory.Langlands.FRep.NoSmall
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.RatModOne
import OAI.Topology.Langlands.CompactOpen

/-! Finiteness of centers from profinite abelianization (P6 fun:straight). -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

open GroupTheory.Langlands Topology.Langlands

open Set

variable {G : Type} [Group G] [TopologicalSpace G]

omit [TopologicalSpace G] in
open Polynomial in
private lemma finite_center_char {Y : FRep ℂ G} (hY : Y.Simple)
    (hd : (range Y.det).Finite) :
    (range (fun x : Subgroup.center G ↦ Y.char x)).Finite := by
  let P (d : ℂ) := X ^ Y.dim - C d
  have hf (d) := finite_setOfPred_isRoot (p := P d) (X_pow_sub_C_ne_zero hY.dim_pos _)
  refine ((hd.biUnion fun d _ ↦ hf d).image (fun a : ℂ ↦ a * Y.dim)).subset ?_
  rintro _ ⟨x,rfl⟩
  have hc (g : G) : Commute (x : G) g := (Subgroup.mem_center_iff.mp x.2 g).symm
  obtain ⟨a, ha⟩ := hY.exists_smul_of_commutes (Y.ρ x) (fun g ↦ (hc g).map _)
  refine ⟨a, mem_iUnion₂.mpr ⟨_, mem_range_self (x : G), ?_⟩, ?_⟩
  · simp only [mem_ofPred_eq, IsRoot, P, eval_sub, eval_pow, eval_X, eval_C]
    change _ - LinearMap.det (Y.ρ x) = 0
    rw [ha, LinearMap.det_smul, LinearMap.det_id, mul_one, sub_eq_zero]
    rfl
  · change _ = LinearMap.trace _ _ (Y.ρ x)
    rw [ha, map_smul, LinearMap.trace_id]
    rfl

private lemma finite_tdc [IsCompactLie G] [TotallyDisconnectedSpace G] : Finite G := by
  obtain ⟨U,hU,hn⟩ := IsLie.nss (G := G)
  obtain ⟨K,hK,hs⟩ := exists_isCO_le hU
  have : DiscreteTopology G := discreteTopology_of_isOpen_singleton_one
    (by simpa [hn K hs] using hK.isOpen)
  exact finite_of_compact_of_discrete

private lemma finite_center [IsCompactLie G]
    (hf : ∀ χ : G →ₜ* ℂˣ, (range χ).Finite) : Finite (Subgroup.center G) := by
  let S := Subgroup.center G
  have : IsClosed (S : Set G) := by
    rw [show (S : Set G) = ⋂ g, {x | g*x = x*g} by
      ext; simp [S, Subgroup.mem_center_iff]]
    exact isClosed_iInter fun g ↦ isClosed_eq (by fun_prop) (by fun_prop)
  suffices TotallyDisconnectedSpace S by exact finite_tdc (G := S)
  constructor
  intro t _ ht x hx y hy
  have conj : IsConj (x : G) (y : G) := by
    apply isConj_of_char_eq
    intro X
    have hc : X.rep.IsContinuous := X.urep.isContinuous_rep
    let χ : G →ₜ* ℂˣ := ⟨X.rep.det.toHomUnits,
      Units.isEmbedding_val₀.continuous_iff.mpr hc.continuous_det⟩
    have hd : (range X.rep.det).Finite := by
      refine ((hf χ).image Units.val).subset ?_
      rintro _ ⟨g,rfl⟩
      exact ⟨_, mem_range_self g, rfl⟩
    let c (z : S) := X.rep.char z
    have : Finite (range c) := finite_center_char X.simple hd
    have hc' : Continuous (rangeFactorization c) :=
      (hc.continuous_char.comp continuous_subtype_val).subtype_mk _
    have eq := (ht.image _ hc'.continuousOn).subsingleton
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    change X.urep.char _ = X.urep.char _
    rw [← X.urep.char_rep]
    exact congrArg Subtype.val eq
  obtain ⟨g,hg⟩ := isConj_iff.mp conj
  rw [Subgroup.mem_center_iff.mp x.2, mul_inv_cancel_right] at hg
  exact Subtype.ext hg

private lemma finite_range_of_tdc [CompactSpace G] [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] (χ : G →ₜ* ℂˣ) : (range χ).Finite := by
  let f := (Units.coeHom ℂ).comp χ.toMonoidHom
  let X := FRep.line f
  have hc : X.IsContinuous :=
    (FRep.isContinuous_line_iff f).mpr (Units.continuous_val.comp χ.continuous)
  have hf := (hc.openKer.finite_image isCompact_univ).image (LinearMap.trace ℂ _)
  refine (hf.preimage Units.val_injective.injOn).subset ?_
  rintro _ ⟨g,rfl⟩
  exact ⟨_, mem_image_of_mem _ (mem_univ g), FRep.char_line _ _⟩

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [HasPicard K] [Picard K] [PicardAb K]

private lemma finite_range_character (χ : K →ₜ* ℂˣ) : (range χ).Finite := by
  let ι := ClosureHom.id ℚ
  let f := picard K ι
  let S := IdeleClass.modOne ℚ
  have hs (x : KF K ι) : f (1,x) ∈ S :=
    (IdeleClass.mem_modOne_iff_time ..).mpr (Picard.time ι (1,x))
  let χ' := χ.comp ((KF.subtype K ι).comp (ContinuousMonoidHom.snd (Multiplicative ℝ) _))
  have hab : IsTopAb f := PicardAb.arith ι
  let ψ : S →ₜ* ℂˣ := (hab.lift χ').comp ⟨S.subtype, continuous_subtype_val⟩
  refine (finite_range_of_tdc ψ).subset ?_
  rintro _ ⟨g,rfl⟩
  let x := (KF.rational K ι).symm g
  exact ⟨⟨_, hs x⟩, hab.lift_apply χ' _⟩

theorem finite_center_quotient [IsCompactLie G]
    (f : K →ₜ* G) (hf : Function.Surjective f) :
    Finite (Subgroup.center G) := by
  apply finite_center
  intro χ
  refine (finite_range_character K (χ.comp f)).subset ?_
  rintro _ ⟨g,rfl⟩
  obtain ⟨x,rfl⟩ := hf g
  exact ⟨x,rfl⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
