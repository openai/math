module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.ManacleAPI
public import OAI.NumberTheory.Langlands.Cloud.Thread

/-!
# Through every scalar slit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

attribute [local instance] Podium.minusQ


omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] in
lemma wn_eq {w : ℝ} (p : 0 < w) : (Cloud.normalize w : ℝ) = w := by rw [Cloud.normalize,dite_eq_left p]

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] in
lemma wn_le {d W : ℝ} (pos : 0 < d) (le : d ≤ W) : Cloud.normalize d ≤ Cloud.normalize W :=
  Subtype.coe_le_coe.mp (by rw [wn_eq pos,wn_eq (pos.trans_le le)]; exact le)

variable (h)
variable (r : ((m.script S).theme I).Records) (o : I → Ribbon m.outpost S) (z : ℚ)

abbrev yearWire (i : I) (A : Tokens) := (h.plate.actor.gear (r i)).v (deg A)

/-- Slit d of every released high, *including joins* (use any ribbon).
The right hand side is the high plate at-width, cast through the
monic gear arrow. -/
theorem plateS_wind {d W : ℝ} (pos : 0 < d) (le : d ≤ W) (i : I) (A : Tokens) :
    plateS h r W (W-d) o z i A = m.A.op.wind (wn_le pos le)
      (X := yearWire h r i A) (plateAt h r d o z i A) := by
  let eye e := (m.A.op.armor.eye (Cloud.normalize e)).eval
  let f := (h.treasury (o i)).award (r i) z A
  change ((m.A.op.scalar _ _).app _).push (if z = 0 then ⊤ else ((eye W).map f).range) =
    m.A.op.wind _ (if z = 0 then ⊤ else ((eye d).map f).range)
  have shift : W - d = (Cloud.normalize W : ℝ) - Cloud.normalize d := by
    rw [wn_eq pos,wn_eq (pos.trans_le le)]
  rw [shift]
  split
  · exact m.A.op.wind_top ..
  · exact m.A.op.wind_range ..


theorem plateS_length {d W : ℝ} (pos : 0 < d) (le : d ≤ W) (i : I) (A : Tokens) :
    rk (plateS h r W (W-d) o z i A) =
      d / W * rk (plateAt h r d o z i A) := by
  have L := m.A.op.wind_rk (wn_le pos le) (X := yearWire h r i A) (plateAt h r d o z i A)
  rw [wn_eq pos,wn_eq (pos.trans_le le)] at L
  rw [plateS_wind h r o z pos le]
  exact L

end OAI.NumberTheory.Langlands.LatticeModifications.KH
