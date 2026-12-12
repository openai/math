module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPEvalAction
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Piece

/-!
Piecewise formula for classes from models.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep

namespace Piece

variable {J I K : Type*} [Category* J] [Category* I] [Category* K]
    (X : J ⥤ I) (Y : Cell J) (i : ℤ) (F : I ⥤ K)
    {S : Sites I} {V : Sites K}
    {P : TrayCoeffs S} {Q : TrayCoeffs V} {g : (V.pre F).Map S}

attribute [local irreducible] CxSh.Arrow.rg CxSh.god

lemma trayView_over (f : TrayCoeffs.Map g P (Q.reindex F)) (x) :
    trayView (X ⋙ F) Y i Q ((f.reindex X).hcell Y i x) =
      map X Y i ((f.arrow.cxOver F).rgOver F)
        (trayView X Y i P x) :=
  view_over X Y i F (Q := Q.cdga.cx) (f.arrow.cxOver F) x

end Piece

namespace Period

open Piece Deligne Weave Arith.Local

variable {p : ℕ} [Fact p.Prime] {L : ℕ}
  {J : Type*} [Category* J]
  {X : J ⥤ SNC (Qpbar p)} (Y : Cell J) (i : ℤ)

attribute [local irreducible] trayView CxSh.Arrow.rg CxSh.god Coeffs.Arrow.hcell
  TraySh.U TraySh.U.map PM.tray

lemma sn_pin
    {x : ((S p L).reindex X).hcell Y i}
    {t : (RSeries p).coh L (cell Y X) i}
    (e : (R p L).hpre (X ⋙ openF p) Y i t = ((sn p L).reindex X).hcell Y i x) :
    pin (X ⋙ openF p) Y i (RSeries p L) t =
      map X Y i (snSeries p L) (trayView X Y i (S p L) x) := by
  erw [← trayView_hpre _ _ _ (R p L) t, e]
  exact trayView_over _ _ _ (openF p) (Q := R p L) (sn p L) x

/-- The given class for generic-side U, after extension from SNC,
matches the arithmetic U-class in extended generic valuation U. -/
@[expose]
def Reaches (D : Cell (Sch p)) (i : ℤ)
    (z : (D.coh (extend (SSeries p L))).H i)
    (a : (ASeries p).coh L D i) : Prop :=
  (D.cohNat (extendMap (snSeries p L))).H i z =
    (D.cohNat (fullUnit (RSeries p L))).H i (locH p L D i a)

lemma reaches_of_piece {x : Piece.H X Y i (SSeries p L)}
    {a : (ASeries p).coh L (cell Y X) i}
    (e : pin (X ⋙ openF p) Y i (RSeries p L) (locH p L _ i a) =
      map X Y i (snSeries p L) x) :
    Reaches (cell Y X) i (send Y i X (SSeries p L) x) a := by
  unfold Reaches
  erw [send_nat, ← e, send_pin]

lemma Square.reaches
    {B : Type} [CommRing B] {M : J ⥤ LogSch}
    {c : LogSch.DChart (Prelog.units B).bundle M} {α : B →+* W p}
    {m : total (X ⋙ SnPair.log _) ⟶ M} {l : LogCenters (X ⋙ openF p ⋙ arith p) .small M}
    (h : Square m l) (hm : OverModel c α m) (hl : OverCenter (X := X ⋙ openF p) c α l)
    (y : (c.UB L).hcell Y i) :
    ∃ a : (ASeries p).coh L (cell Y X) i,
      Reaches (cell Y X) i (send Y i X (SSeries p L)
        (trayView X Y i (S p L) ((hm.gen L).hcell Y i y))) a ∧
      ∀ n, (V p n L).hpre (X ⋙ openF p) Y i (eval p n L _ i a) =
        (hl.eval (fine L) n).hcell Y i y := by
  obtain ⟨a,e,d⟩ := h.exists_a hm hl Y i y
  exact ⟨a, reaches_of_piece Y i (sn_pin Y i e), d⟩

end Period
end OAI.NumberTheory.Transcendence.Deep
