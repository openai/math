module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArSlice
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPLoc

/-! Valuation-site U gives skyscraper cochains. -/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep

lemma valPL_move_isIso (s : ValScale) {X Y : PairScheme} (f : X ⟶ Y) :
    ((valPL s).move f).IsIso :=
  fun _ => PLRing.Hom.id_isIso

namespace ValBase

variable {J : Type*} [Category* J] {G : J ⥤ PairScheme}
    {B : Type} [CommRing B]

lemma ub_move_isIso (u : ValBase G B) (L : ℕ∞) {i j} (f : i ⟶ j) :
    ((u.chart.UB L).move f).IsIso := by
  unfold PLRingCoeffs.Chart.UB
  rw [PLRingCoeffs.Chart.Valid.univ_move]
  exact TraySh.U.map_isIso _ _ _ _ (fun _ => Tray.Hom.id_isIso) (valPL_move_isIso _ _)

lemma ub_pull (u : ValBase G B) (L : ℕ∞) {i j} (f : i ⟶ j) :
    ((u.chart.UB L).cdga.cx.map f).IsPull :=
  fun x => (u.ub_move_isIso L f x).toBijective.component_bijective


variable {k Z : Type} [Field k] [CommRing Z] {ι : Z →+* k}

lemma ub_sky (u : ValBase (arSpace ι) B) (L : ℕ∞) :
    ArPair.Skyscraper (u.chart.UB L).cdga.cx.Rsections :=
  arSites.skyscraper_of_isPull _ fun _ => u.ub_pull L _

end ValBase

namespace Period

variable (p : ℕ) [Fact p.Prime]

lemma a_sky (L : ℕ) : ArPair.Skyscraper (ASeries p L) :=
  (baseZ p).ub_sky L

lemma r_sky (L : ℕ) : ArPair.Skyscraper (RSeries p L) :=
  (baseK p).ub_sky L

lemma r_bdd (L : ℕ) : Cx.BoundedBelowF (RSeries p L) :=
  ⟨0, fun _ => (tray_GE (R p L) _).Rsections⟩

open Arith.Local

lemma r_div (L : ℕ) (X : (SchFT (Qpbar p))ᵒᵖ) (i : ℤ) :
    Function.Bijective fun x : ((RSeries p L).obj X).E i => p • x := by
  let : (Rc p L).Scalar (Qpbar p) :=
    ((baseK p).chart.valid_basic.base L).scal.scalar
  simpa only [Nat.cast_smul_eq_nsmul] using
    (pUnit p).smul_bijective (β := ((Rc p L).Rsections.obj X).E i)

end Period
end OAI.NumberTheory.Transcendence.Deep
