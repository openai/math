module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Haul
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Larder
public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray

/-!
# Common room and physical tray

The `Chalet` uses a shore of unary residuals with one chosen
center for the marked footprint. Both high and low shows will work
over such a chalet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna

open Wall Drift _root_.Filter MGL Supply

variable [GenericKit.{0}] {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {B : Backdrop} {hub : Col} {f : Face} {t : Tuner}
    (a a' : Antenna S B hub f t)

/-- A physical room domain at radius d. -/
structure Chalet [VelocityKit.{0}] where
  shore : Shape (a.l.roster Unit)
  cove : shore.Coast
  foot : a.l.geometry.Foot
  snow (T : Tray a.l shore) {D : Dress} (P : a.s.Party a.o D) : ℝ → Set (a.s.dome D)

namespace Chalet
variable [VelocityKit.{0}] {a} (c : a.Chalet)

abbrev Rink := Tray a.l c.shore
abbrev Race := Finset c.shore.Coast
abbrev Vault (_ : a.Chalet) := Set (FinGL S.n F)

structure Team (A : c.Race) : Prop where
  apart : (A : Set c.shore.Coast).Pairwise Shape.Coast.Apart
  cove : c.cove ∈ A

structure Neat (A : c.Race) (n : ℕ) (K : c.Vault)
    (r x : ℝ) (T : c.Rink) : Prop where
  spaced : ∃ V, T.Spaced A V
  has : T.Has c.cove c.foot
  few : Fintype.card T.ι ≤ n
  roof : T.Roof K (cuspy x)
  loss (y) : y ∈ A → T.loss y ≤ cuspy x ^ (-r)

end Chalet

structure Together (b : Buffet) (D : Dress) : Prop extends b.Sizes D where
  lead : a.s.Wears D
  partner : a'.s.Wears D

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna
