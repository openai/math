module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Spread.Tap
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Party.Spout

/-! Spot raw tariffs through channels (detector-side objective). -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open _root_.Filter _root_.Topology Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {I : Type} {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {o : Beacon B I}
    {l : S.Scope o.p} {s : Study l I} {t : Deck s}
    {R : Record t} {r : Treaty R} {D : Dress}

namespace Spread
variable (q : Spread r) (P : s.Party o D)

def Raw (ρ) (z : r.plate) (x : Σ i, s.sites D i) (lo hi : ℝ) :=
  x.2.Inside s.r.x (s.r.micro x.1) D.hull ∧
  (s.stock D x.1).Taut (o.out x.1).vox (s.music D x.1 x.2) ∧
  q.Spot ρ (q.b.ceiling ρ) z (x.2.pair P.w.slot) lo hi

def Channels (ρ) :=
  ∀ z, P.Channels (q.b.ceiling ρ) (q.Raw P ρ z)

def Awake := ∀ᶠ ρ in 𝓝[>] (0:ℝ), q.Channels P ρ

end Spread
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
