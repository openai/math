module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Charge
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Council
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Bracket

/-! Small local data exporting a bourse. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Peak Rees Supply Lab Wall

variable [Serre.Available.{0}]
variable {I : Type} {B : Machine I} {p : Lamps B}
variable {r : Roster} {S : Shape r} {x y : Pod S B}
variable {A : Type}

/-- Wheel assembly data over two slots. The sole field is a function
`a ↦ Chest`; in particular there is no dependency on the outer calendar. -/
structure Booth {U : UFrame I} (A : Type) (d : WheelDial U p)
    (x y : Pod S B) where
  chest (a : Bracket x y) : Chest A d a.box

variable [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}

@[instance_reducible]
def Booth.bourse {U : UFrame I} {d : WheelDial U p} (b : Booth A d x y) (Ω : A) :
    Bourse x y (till U p) A where
  base := {
    obj a := (b.chest a).cash
    map {a a'} f := (b.chest a).map (b.chest a') f
  }
  pays a a' f := (b.chest a).Earns (b.chest a') f
  delta j := {
    obj a := (b.chest a).delta Ω j
    map {a a'} f := (b.chest a).deltaMap Ω j (b.chest a') f
  }
  beta j m a := (b.chest a).beta Ω j m

namespace Scope

variable (s : Scope μ Ω) {D : Type}

/-- Annual spectrum for this frame given prices. -/
abbrev spectrum (P : Register p s.R D) :=
  P.spectrum (fun _ m => μ (s.cell m)) (fun _ m => s.cell_pos m)

/-- Its annual passage. -/
abbrev lease (P : Register p s.R D) (u : Station I) :=
  (s.spectrum P).lease (fun k : s.R.Pick => fun yi => k yi.1) (s.R.station u)

/-- Its reader. -/
abbrev reader (P : Register p s.R D) (U : UFrame I) :=
  (s.spectrum P).reader (s.R.frame U)

end Scope

abbrev Council.st (v : Council S B) := v.wharf.st

namespace Booth

variable {s : Scope μ Ω} {v : Council S B} {d : WheelDial v.st.U p}
variable (b : Booth A d x y)
variable (q : Duo x y (v.arena s.R))
variable (P : Register p s.R (v.arena s.R).Yaw)

/-- The wheel rates for the annual reading at this bracket and aperture. -/
abbrev rates (a : Bracket x y) (j : ℚ) (t : s.R.T) (m : s.R.M t) :=
  P.prices t m (Bracket.tag q a j).yaw

def Files (c : Clock) : Prop :=
  ∀ h a, Bracket.Open q h a → ∀ j ∈ Set.Ioc 0 h,
    (b.chest a).Charged c s j (rates q P a j)

def Valid : Prop :=
  (b.bourse Ω).Valid q (s.lease P v.st) (s.reader P v.st.U)

end Booth

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
