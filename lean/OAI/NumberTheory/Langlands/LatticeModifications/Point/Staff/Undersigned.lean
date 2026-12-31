module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Treaty
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Haul
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Listen
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Ceremony

/-! Shelf-side guarantee; independent of full spread and calibration. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open _root_.Filter _root_.Topology Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {I : Type} {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {o : Beacon B I}
    {l : S.Scope o.p} {s : Study l I} {t : Deck s}
    {R : Record t} {r : Treaty R} {D : Dress}


abbrev Deck.table (t : Deck s) (hd : s.Wears D) (Y : t.D.Rig) :=
  (G s hd).glimpse (r := s.r) rfl Y

def Treaty.Undersigned [Serre.Available.{0}] (r : Treaty R) :=
  ∀ {b : Buffet} {D} (P : s.Party o D), b.Sizes D →
  ∀ {Y : t.D.Rig} (e : R.X.Arrow Y),
    ∃ fee, (∀ u, b.Warranty r.pantry P.face P.backing (s.home D)
      (s.t.sched.harvest D.hull) u e fee) ∧
      ∀ (x : s.dome D) n, Tendsto (t.table P.w Y n) x.f (𝓝 (fee n x))

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
