module
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirDerived
import OAI.NumberTheory.Langlands.Wires.ApertureTrim

/-! Fully faithful comparison. -/

public section
namespace OAI.NumberTheory.Langlands.Reservoir
open DG _root_.CategoryTheory Limits Filter
open scoped Ac

variable {I : Type} (U : UFrame I) (P : I → Cloud) (w : Width)
  [U.CI] [Serre.Available.{0}] [Brew] [∀ i, QLinear (P i).C] [Db.Law] [BUP.Law]

private theorem pos_zero (n : ℤ) (hn : 0 < n) (X : (U.brew P).N)
    (Y : basin U P w)
    (f : (Cuts.into (canal U P w)).obj ((U.brew P).W.aperture w X) ⟶
      (D U P w).triCat.shift ((Cuts.into (canal U P w)).obj Y) n) : f = 0 := by
  let slot := U.tankSlot P (le_refl w.val) X
  let e : (Cuts.into (canal U P w)).obj ((U.brew P).W.aperture w X) ≅
      (Cuts.into (intake U P w)).obj slot :=
    (Cuts.into (intake U P w)).mapIso (U.pumpSlot P (le_refl w.val) X).cat
  rw [← cancel_epi e.inv, comp_zero]
  refine (Db.step_match U (ap P w)).toMatches.zero_shift_trim
    (X := (Db.stepBend U (ap P w)).lift (fill U P w slot))
    (Y := (Db.stepBend U (ap P w)).lift (stream U P w Y)) (c := 2)
    ?_ ?_ (e.inv ≫ f)
  · exact .of_forall fun i ↦ (P i).W.aperture_trims w _
  · exact .of_forall fun i ↦ Db.positive_zero ((P i).W.aperture_lifts w _) n hn

private theorem canal_effaces :
    Db.Effaces (D := D U P w) (Cuts.into (canal U P w)) := by
  intro n hn X Y f
  obtain ⟨T, p, hp⟩ := (U.brew P).W.panel_covers w X
  exact ⟨_, p, hp, pos_zero U P w n hn T Y _⟩

theorem cmp_ff : (cmp U P w).h.Full ∧ (cmp U P w).h.Faithful := by
  obtain ⟨h, k⟩ := Db.ff_realize (canal_full ..) (canal_faithful ..)
    (canal_effaces U P w) (Db.vehicleEnh_up _ (canal_exact U P w))
  let e := DMap.hMk (Db.vehicleEnh _ (canal_exact U P w))
  exact ⟨Functor.Full.of_iso e.symm, Functor.Faithful.of_iso e.symm⟩

end OAI.NumberTheory.Langlands.Reservoir
