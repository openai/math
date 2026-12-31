module

public import OAI.NumberTheory.Langlands.MoveArch
public import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
public import OAI.NumberTheory.Langlands.Genuine
public import OAI.NumberTheory.Langlands.MotionWeil
import OAI.NumberTheory.Langlands.MotionArc.ArcCompare
import OAI.NumberTheory.Langlands.ProlongExists

/-!
# Compatibility with Weil localization
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.NumberField GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [FullLocalBasic K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

namespace Prolong

lemma toWeil_locFin [StabProjection K] {v : FinPlace F} (P : Prolong K ι v) (x) :
    P.toWeil ⟨P.locFin x, P.locFin_mem x⟩ = P.proj x.1 :=
  (P.toWeil_eq_iff ..).mpr (P.gal_locFin x)

variable [HasPicard K] [FullLocalPicard K]
  {f : MotionHom K GlobalWeilCompact}


theorem localization_locInf [FullLocalMoveArch K] {v : InfinitePlace F} (P : Prolong K ι v)
    (h : ∀ {E : Type} [Field E] [NumberField E] (ι' : ClosureHom ℚ E) z,
      GW.classArith ι' (f.homF ι' z) = picard K ι' z) :
    IsWeilLocalization ι v P.loc ((f.homF ι).comp P.locInf) := by
  refine ⟨P.loc_base, fun x => (f.gal_homF _ _).trans (P.gal_locInf x), ?_⟩
  intro E _ _ ι' a w l hl g hg hs x y e
  obtain ⟨Q,rfl⟩ := exists_loc K ι' w l hl
  obtain ⟨b,ba,bg⟩ := LocalArc.exists_square P Q a.f g hg hs
  cases w with
  | finite => cases b.restrict
  | infinite w =>
    obtain ⟨c,hc,cb,cg⟩ := b.exists_strictArch
    replace cg := cg.trans bg
    clear bg
    subst g
    obtain ⟨z,-,hz⟩ := (f.arc c.a).inner_of_f a (cb.trans ba)
    have hy : y = z * f.homF ι' (Q.locInf x) * z⁻¹ := by
      apply a.map_injective
      rw [e, hz, ← f.homF_map, hc]
      rfl
    change GW.classArith _ y = _
    rw [hy, map_mul, map_mul, map_inv, mul_comm _ (_⁻¹), inv_mul_cancel_left,
      h, FullLocalPicard.picard_inf]

end Prolong

variable [HasPicard K]

theorem Prolong.picard_locFin [StabProjection K] [PicardLoc K]
    {v : FinPlace F} (P : Prolong K ι v) (x) :
    picard K ι (P.locFin x) = IdeleClass.single v (LocalWeil.classArith _ (P.proj x.1)) := by
  have e := P.picard_apply ⟨P.locFin x,P.locFin_mem x⟩
  rw [P.locClass_apply,P.toWeil_locFin] at e
  exact e

namespace IsWeilMap

variable {f : MotionHom K GlobalWeilCompact}
    (h : IsWeilMap f)

include h

theorem locInf [FullLocalMoveArch K] [FullLocalPicard K]
    {v : InfinitePlace F} (P : Prolong K ι v) :
    IsWeilLocalization ι v P.loc ((f.homF ι).comp P.locInf) :=
  P.localization_locInf h.classArith_homF

variable [StabProjection K] [HasWeilMap K]
    {v : FinPlace F} (P : Prolong K ι v)

theorem locFin :
    ∃ l, IsWeilLocalization ι v P.loc l ∧
      ∀ x, f.homF ι (P.locFin x) = l (P.proj x.1) := by
  obtain ⟨l,hl,he⟩ := h.localize P
  refine ⟨l, hl, fun x => ?_⟩
  rw [← P.toWeil_locFin]
  exact (he ⟨_,P.locFin_mem x⟩).symm

theorem genuineLocFin [GenuineWeil K] :
    ∃ l, IsWeilLocalization ι v P.loc l ∧
      ∀ x, f.homF ι (P.genuineLocFin x) = l x.1 := by
  obtain ⟨l,hl,he⟩ := h.locFin P
  exact ⟨l,hl,fun x => by rw [P.genuineLocFin_apply, he, P.proj_projEquiv_symm]⟩

end IsWeilMap
end OAI.NumberTheory.Langlands
