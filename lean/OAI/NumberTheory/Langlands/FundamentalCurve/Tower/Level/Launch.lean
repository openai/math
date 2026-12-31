module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Rack
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.OrderSale
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Transfer

/-!
# Preparing a launch
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
@[expose] public section

open Pairing HeckeLFunctions Align

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K]
variable {L : T.Level} {H : Harmonic L.ground.K} {n : ℕ} {ι J : Type}
local notation "K" => (L.groundKit H)

open ED Forms Sites
variable {D : Display B.k} {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [L.CoreScores] [L.Running]

/-- Order system with test data for an ordinary chart. -/
structure Dock (L : T.Level) (H : Harmonic L.ground.K) (n : ℕ)
    (D : Display B.k) (P : Type) [AddCommGroup P] [Lattice P] where
  o : Orders D P
  data : D.Obj (.op ((L.groundKit H).A ((L.groundKit H).ord n)))
  s : o.S

variable (z : Dock L H n D P) (r : Rack L H n ι J)

abbrev Dock.test : D.Test := ⟨_,z.data⟩

abbrev Rack.booth (r : Rack L H n ι J) (z : Dock L H n D P) :=
  r.desk (OrderSale z.o z.test z.s r.pricing)

variable [Points B.k]
local notation "Panel" => Kit.full K (Kit.ord K n)

def Rack.Covers (r : Rack L H n ι J) (z : Dock L H n D P) : Prop :=
  ∀ p, ((Panel).reading p).Sees ((z.o.patch z.s).on z.test) →
    ∀ n, ∃ j w, ∀ i, p n i = r.pose (r.pick j) i * w

abbrev Dock.Accepts (m : Metering K) (t : (K).T n) (p e : P) (ε : ℝ) : Prop :=
  ∃ E, Approx z.o z.test Panel m z.s t p e ε E

variable [Division] [Algebra K0 B.k] [Points.FramesAPI B.k]

structure Launch (m : Metering K) : Prop where
  law : z.o.Law
  ready : (r.booth z).Ready
  tariff : L.transverse.Tariff
  weaving : Weaving (r.booth z).back L.hScalar
  transfers : (r.booth z).Transfers (m.marking ((K).ord n)) L.hScalar L.transverse
  issue {t p e δ b ε} :
    z.o.Fits z.s p → z.o.Fits z.s e →
    (r.booth z).Ticket (m.marking ((K).ord n)) L.transverse t (p-e) (-p-e) δ b →
    δ ≤ ε → b ≤ ε → z.Accepts m t p e ε

/-- General launch mechanism (under correct transverse metering). -/
def Factory (m : Metering K) : Prop :=
  ∀ {n : ℕ} [NeZero n] {ι J : Type} {D : Display B.k} {P : Type} [AddCommGroup P]
    [Lattice P] [Module ℝ P] [IsOrderedAddMonoid P] (z : Dock L H n D P)
    (r : Rack L H n ι J), z.o.Law → r.Seeded → r.Covers z → Launch z r m

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
