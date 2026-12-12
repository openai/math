module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ClosureLattice

/-!
# Action elementary cases

The center estimate for general gates can be bootstrapped from
base cases, as can the activity and volume properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Filter Topology

variable {ι : Type}

section
variable [Hot] (C : PriceSystem ι)

namespace Twist
variable {X Y : Safe C.mood}

def displacement (g : Twist X Y) (hg : g.Active C) : ℝ :=
  dist (roomO C Y) ⟨_,hg⟩

def ControlsDisplacement (g : Twist X Y) : Prop :=
  g.Active C ∧ vol (g.move C (zeroPt C X)) = 0 ∧
  ∀ h h2, (g.par g).displacement C h2 ^ 2 ≤ 2 * g.displacement C h ^ 2

end Twist

structure DisplacementLaws : Prop where
  fixes {X Y : Safe C.mood} (g : Twist X Y)
    (h : AdmissibleGate.Tight C.mood g.mat) (h' : AdmissibleGate.Tight C.mood g.back) :
    g.move C (zeroPt C X) = zeroPt C Y
  dial (X : Safe C.mood) (z hz h k) :
    (AdmissibleGate.dial X z hz h k).twist.ControlsDisplacement C
  active {X Y : Safe C.mood} (g : Mov X Y) : g.Active C

end

/-- Zero asymptotic volume shift. -/
def Mov.Flat {m : ValuedScale ι} {X : Safe m} (g : Mov X X) : Prop :=
  Tendsto (fun i => m.t i * Real.log (m.v (g.mat i).det) / X.dim i) m.U (𝓝 0)

lemma Mov.flat_of_det {m : ValuedScale ι} {X : Safe m} (g : Mov X X)
    (h : ∀ᶠ i in m.U, m.v (g.mat i).det = 1) : g.Flat :=
  tendsto_const_nhds.congr' (h.mono fun _ hi => by simp [hi])

/-- Assembly premise. Elementary gates, even with coefficient field
enlarged (full gates), and recognition of flat isomorphisms. -/
class DisplacementTheory : Prop where
  ok {ι : Type} [Hot] (C : PriceSystem ι) : DisplacementLaws C
  mov_ok {ι : Type} {m : ValuedScale ι} {X : Safe m} (g : Mov X X) (h : g.Flat) :
    AdmissibleGate.OK m X X g.mat g.back

abbrev Mov.toAdmissibleGate [DisplacementTheory] {m : ValuedScale ι} {X : Safe m} (g : Mov X X) (h : g.Flat) : AdmissibleGate X X :=
  ⟨_, _, DisplacementTheory.mov_ok g h, g.field, g.field'⟩

lemma Mov.active [Hot] [DisplacementTheory] (C : PriceSystem ι) {X Y : Safe C.mood} (g : Mov X Y) :
    g.Active C :=
  (DisplacementTheory.ok C).active g

namespace Mov
variable [ClosureTheory] [DisplacementTheory] {σ : Kind} (C : PriceSystem ι) {X Y : Safe C.mood}

def act (g : Mov X Y) (x : Zone σ C X) : Zone σ C Y :=
  g.toTwist.act C (g.active C) x

@[simp] lemma val_act (g : Mov X Y) (x : Zone σ C X) : (g.act C x).val = g.move C x.val := rfl

end Mov

end OAI.NumberTheory.Transcendence.PeriodBounds
