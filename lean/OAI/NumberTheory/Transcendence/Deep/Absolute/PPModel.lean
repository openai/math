module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPSpec
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPOmega
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPEval
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Piece
public import OAI.NumberTheory.Transcendence.Deep.Integral.Period

/-!
# Compatibility with model evaluation

For a diagram of good pairs with a model, consider an integral
universal tray cohomology class on the model. Evaluate it on log
differentials in the generic fibre. Suppose we obtain the reduction
of a log de Rham class x up to the given filtration cutoff.

Then the period comparison applied to x agrees (at this filtration cutoff)
with what one gets by evaluating the model class on valuation rings in PD
period rings. See `PP.Model`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep

open Arith.Local LogFam Geo

namespace Period

variable {p : ℕ} [Fact p.Prime] {J : Type*} [Category* J]
    (X : J ⥤ SNC (Qpbar p)) (Y : Cell J) (i : ℤ)

def snView :
    (coeffs (X ⋙ snF p)).hcell Y i ≃+
      Piece.H X Y i (Log (Qpbar p)) :=
  Piece.view X Y i (coeffs (snF p))

/-- De Rham class associated to a log de Rham cohomology class on pairs. -/
def snClass :
    (coeffs (X ⋙ snF p)).hcell Y i →+ (Y.map (X ⋙ openF p)).HD i :=
  (Piece.record X Y i _ (LogToD (Qpbar p))).comp
    (snView X Y i).toAddMonoidHom

variable (Z : J ⥤ SchFT (Qpbar p))

/-- Switch from integral periods on the cell to ones on the diagram. -/
abbrev toPiece (L : ℕ∞) :
    PP.PC p L ⊗[ℤ_[p]] (Y.map Z).ETZ p i →ₗ[PP.PC p L]
      PP.PC p L ⊗[ℤ_[p]] Y.ETZX (Z ⋙ SFT.forget _) p i :=
  (Y.mapETZX Z (SFT.forget _) p i).toLinearMap.baseChange _

variable {Z Y i}

/-- x and y have matching periods: pp(x) has a lift to integral
periods, which can be verified at all finite precisions against
evaluations of y. -/
def Ticket (pp : PP) (L : ℕ)
    {M : J ⥤ LogSch} {B : Type} [CommRing B]
    {c : LogSch.DChart (Prelog.units B).bundle M} {α : B →+* W p}
    {l : LogCenters (Z ⋙ arith p) .small M} (hl : OverCenter c α l)
    (x : (Y.map Z).HD i) (y : (c.UB L).hcell Y i) : Prop :=
  ∃ t, pp.trunc L x = PP.pay L t ∧
    ∀ n, PM.period p (.fine L) n ((baseO p).reindex Z) Y i (toPiece Y i Z L t) =
      (hl.eval (.fine L) n).hcell Y i y

end Period

namespace PP

open Period

class Model (pp : PP) : Prop extends Spec pp where
  sn {p : ℕ} [Fact p.Prime] {J : Type} [SmallCategory J]
    {X : J ⥤ SNC (Qpbar p)} {Y : Cell J} {i : ℤ} {M : J ⥤ LogSch}
    {B : Type} [CommRing B] {c : LogSch.DChart (Prelog.units B).bundle M} {α : B →+* W p}
    {m : total (X ⋙ snF p) ⟶ M} {l : LogCenters ((X ⋙ openF p) ⋙ arith p) .small M}
    (sq : Square m l) {hm : OverModel c α m}
    (hl : OverCenter (X := X ⋙ openF p) c α l) {L : ℕ}
    {x} {y} (r : hm.Agrees (permits_sn X) L x y) :
    Ticket pp L hl (snClass X Y i x) y

end PP

end OAI.NumberTheory.Transcendence.Deep
