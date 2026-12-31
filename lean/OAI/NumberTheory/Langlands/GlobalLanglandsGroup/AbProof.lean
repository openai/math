module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardAb.Ab
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Twist
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RankOne
import OAI.GroupTheory.Langlands.TopAbMore
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.PeterWeylDual
import OAI.NumberTheory.Langlands.AdeleDiscrete

/-! The Picard map as abelianization (P6 fun:straight). -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open GroupTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasPicard K] [Picard K]

lemma picard_proper : IsProperMap (picard K ι) := by
  apply isProperMap_of_comp_of_t2 (picard K ι).continuous (IdeleClass.time F).continuous
  change IsProperMap (⇑(IdeleClass.time F) ∘ picard K ι)
  rw [show ⇑(IdeleClass.time F) ∘ picard K ι = Prod.fst from funext (Picard.time ι)]
  exact isProperMap_fst_of_compactSpace

variable [HasCoeff K] [Corr K] [TwistCorr K]

private lemma picard_topAb : IsTopAb (picard K ι) := by
  apply IsTopAb.of_proper (picard_proper ..) (Picard.surjective ι)
  intro z hz
  change picard K ι z = 1 at hz
  have ht : z.1 = 1 := by rw [← Picard.time, hz, map_one]
  let p : ZF K ι →ₜ* _ := (TopAb.mk (KF K ι)).comp
    (ContinuousMonoidHom.snd (Multiplicative ℝ) _)
  have hk : p z = 1 := by
    apply isConj_one_left.mp
    apply isConj_of_char_eq
    intro X
    let x := X.val.comp p
    have hd : x.dim = 1 := (X.val.dim_comp p).trans
      (X.urep.dim_rep.symm.trans X.simple.dim_of_comm)
    obtain ⟨π,hπ⟩ := Corr.surjective K ι x (URep.Class.simple_of_dim_one hd) hd
    unfold x at hπ
    rw [← map_one p]
    change X.val.char _ = X.val.char _
    rw [← X.val.char_comp, ← X.val.char_comp, ← hπ,
      coeff_rankOne_char_of_dim K ι π (Corr.dim ..),
      coeff_rankOne_char_of_dim K ι π (Corr.dim ..),
      picardGeom_apply, hz, inv_one, map_one (picardGeom K ι)]
  rw [← (TopAb.isTopAb_mk _).ker]
  change TopAb.mk _ z = 1
  let i : KF K ι →ₜ* ZF K ι := ContinuousMonoidHom.inr _ _
  change TopAb.mk _ z.2 = 1 at hk
  rw [show z = i z.2 from Prod.ext ht rfl, ← TopAb.map_mk, hk, map_one]

theorem picardAb : PicardAb K where
  arith ι := picard_topAb K ι
  geom ι := (picard_topAb K ι).inv

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
