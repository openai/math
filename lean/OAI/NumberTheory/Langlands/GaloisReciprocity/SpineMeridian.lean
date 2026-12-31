module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone.Extra
public import OAI.NumberTheory.Langlands.GaloisReciprocity.ForwardMeridian
import OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian.Book
import OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian.Normalize
import OAI.NumberTheory.Langlands.FiniteIdeleStructure
import OAI.ArithmeticGeometry.Langlands.Avatar.Realization
import OAI.NumberTheory.Langlands.FRep.GeomBasic

/-! Meridian availability from district, avatars, and operations. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticGeometry.Langlands

open Meridian

private lemma pin {F : Type} [Field F] [NumberField F] (D : District F) :
    Nonempty (Pin F) := by
  have := D.pid
  refine D.pin (fun x => ?_) (fun x => ?_)
  · rw [← IdeleClass.mk_mem_level_iff, IdeleClass.level_empty_of_pid]
    trivial
  · rw [← mem_sUnits, sUnits_empty]
    rfl

variable [PeriodRings]

private lemma op [GeoAPI] : Ops where
  pi {F} _ _ {I} _ {A} hg he := by
    let := Fintype.ofFinite I
    refine ⟨FRep.geometric_pi_iff.mpr hg, fun τ j hj => ?_⟩
    rw [FRep.ht_pi hg, Multiset.mem_sum] at hj
    obtain ⟨i, -, hi⟩ := hj
    exact he i τ j hi
  iso e g h := ⟨e.geometric_iff.mp g, fun τ j => by rw [← e.ht]; exact h τ j⟩

theorem haveMeridian [LocalWDData] [Backbone] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine]
    {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : HasMeridian T.K := by
  have : HasAvatar := ⟨Avatar.effective⟩
  have := op
  exact Meridian.hasMeridian (fun _ _ _ => pin)

end OAI.NumberTheory.Langlands.GaloisReciprocity
