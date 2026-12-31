module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Frond
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Zenith
public import OAI.NumberTheory.Langlands.LatticeModifications.Buyer
import OAI.NumberTheory.Langlands.LatticeModifications.Inspection

/-!
# Single aggregate measurement hypothesis

`Raw`: instead of asking for horizontal measurements of all the
points through the given system, ask for measurements (in an
approximate sense) of the **saturation** itself.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Wall Moray Filter Inspector KH PIT
open scoped _root_.Topology

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S}

namespace Dais

def Probe (P : Pulp W) (D : Daylight S) {g : Rise P.l Unit} (Q : Pantry g)
    (f : Face) (j : ℕ) (v : S.FanMap) (ε : ℝ) (x : Qty) (b : ℚ) : Prop :=
  ∃ (I : Type) (U : UFrame I) (u : Face) (d : Deck U), ∃ A n y,
    Berth P.t f u d ∧
    Tier d f 3 x A n ∧
    StampSat (o := P.out) d P.t j (Q.district D v) b (glyph d A) y ∧
    Anther.Within (o := P.out) U P.t P.turn y ε

def Raw (P : Pulp W) (D : Daylight S) {g : Rise P.l Unit} (Q : Pantry g)
    (K : Set S.clock.Color) (f : Face) (j : ℕ) (v : S.FanMap) : Prop :=
  ∀ ε : ℝ, 0 < ε → Anther.Cofinal f (Q.rate D K) (Probe P D Q f j v ε)

end Dais

open Dais

variable [Serre.Available.{0}]
  {D : Daylight S} {r : Reservoir} {c : Census}
  {P : Pulp W} {g : Rise P.l Unit} {Q : Pantry g}
  {K : Set S.clock.Color} {f : Face} {j : ℕ} {v : S.FanMap}
  {x : Qty} {b : ℚ}

namespace Inspector.Frond

variable (h : Frond D r c P.out P.l)
include h

/-- Saturation samples imply samples in the sense of `Sniff`
(with loss of arbitrarily small tolerance). -/
theorem sniff (gate : Q.Gate r K P.t f j)
    (live : XP.Live f (Q.rate D K) x b) (bp : 0 < b)
    {ε η : ℝ} (lt : ε < η)
    (p : Probe P D Q f j v ε x b) :
    Anther.Sniff Q D K P.t f j v (o := P.out) P.turn η x b := by
  obtain ⟨op, ok⟩ := gate.serve h.fuel v
  obtain ⟨_, _, _, _, _, _, z, berth, tier, sat, near⟩ := p
  refine ⟨_, _, _, _, _, _, _, berth, ok.paid berth, tier, ?_⟩
  have dist := sat.unique ((h.garnish berth ok).saturated tier live bp)
  filter_upwards [near, dist.eventually (gt_mem_nhds (sub_pos.mpr lt))] with i near small
  obtain ⟨y, bound⟩ := near
  refine ⟨y, ?_⟩
  refine lt_of_le_of_lt
    (div_le_div_of_nonneg_right (rdist_triangle _ (z i) _) (Terrain.unit_pos ..).le) ?_
  rw [add_div]
  exact (add_lt_add bound small).trans_eq (add_sub_cancel _ _)

theorem escrow_raw (gate : Q.Gate r K P.t f j)
    (p : Raw P D Q K f j v) : P.Escrow D Q K f j v := by
  intro ε ep l u hp lt n
  obtain ⟨_, _, high, lo, hi, live, probe⟩ := p _ (half_pos ep) l u hp lt n
  exact ⟨_, _, high, lo, hi, live,
    h.sniff gate live (hp.trans_lt lo) (half_lt_self ep) probe⟩

theorem probe (clr : P.Clears D r Q K f j v)
    (live : XP.Live f (Q.rate D K) x b) (bp : 0 < b)
    {ε : ℝ} (ep : 0 < ε) :
    Probe P D Q f j v ε x b := by
  obtain ⟨R, ok⟩ := clr
  obtain ⟨d, under, covers⟩ := room ok.ne
  have berth : Berth P.t f f d := ⟨le_rfl, ok.fits, under, covers⟩
  obtain ⟨A, n, tier, _⟩ := ticket under covers 3 live.white
  refine ⟨_, _, _, _, _, _, _, berth, tier,
    (h.garnish berth ok).saturated tier live bp, Eventually.of_forall fun i => ?_⟩
  refine ⟨R b (glyph d A i), ?_⟩
  simpa only [Backdrop.Opals.visit, rdist_self, zero_div]

theorem raw (clr : P.Clears D r Q K f j v) :
    Raw P D Q K f j v := by
  intro ε ep l u hp lt n
  obtain ⟨_, _, high, lo, hi, live, -⟩ := clr.escrow ε ep l u hp lt n
  exact ⟨_, _, high, lo, hi, live, h.probe clr live (hp.trans_lt lo) ep⟩

end Inspector.Frond

end OAI.NumberTheory.Langlands.LatticeModifications
