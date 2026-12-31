module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Cab
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Pot
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Primed
import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Circuit
import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.RelayRace
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Rent
import OAI.NumberTheory.Langlands.LatticeModifications.XP.Fuse
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve

/-!
# Billing the show

One Era appointment. OnAir at both salaries, with common prescription of crossed
Spots. Given the joint room and smooth invoice for this prescription, issue the
treaty. Positive chamber renewal: enter Pot's spring. This does not assume
we already had treaty earnings or renewal at other appointments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open Lease Cuisine Tide Stereo PIT Supply Emission Sleeve Filter
open scoped Ac Topology

variable {I : Type}

private theorem tickets {s : Station I} {l : I → Marker}
    (rich : Placeable s l) (hs : s.Adjusted) (M : Machine I)
    {q w} (white : s.F.White q) (w₀ : 0 ≤ w) :
    ∃ A E, Slot (M := M) s A l q E w := by
  have spare : RoleSpare s.U (fun _ => ∅) :=
    ⟨id, tendsto_id, Eventually.of_forall fun _ t e => (Finset.notMem_empty t e).elim⟩
  obtain ⟨A, lit, fare, _⟩ := rich.place hs white spare
    (Eventually.of_forall fun _ => Kit.empty_before _ _)
  obtain ⟨E,tends⟩ := Quest.mass_exists M s l w₀
  exact ⟨A,E,lit,fare,tends⟩

variable {t : Twin} {Z : Type} {z : Zoom t Z}

private theorem dryTurn (good : t.Good) (i) (pos : 0 < z.aperture i) (w)
    (h : (subface t i).Sunray w) :
    XP.Live (subface t i) (z.aperture i) w 0 := by
  have white := XP.Torches.white_unary h (by
    cases i
    · exact ⟨_,good.left⟩
    · exact ⟨_,good.right⟩)
  exact ⟨white, le_rfl, mul_nonneg pos.le
    (Finset.sum_nonneg fun c _ => h.nonneg c)⟩

def Zoom.Smooth (z : Zoom t Z) : Prop :=
  ∀ i q Ω, ContinuousOn (fun b => z.xi i q b Ω) {b | z.lease i q b}

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] [GeneralizedBooleanAlgebra Z]
variable {T : Theme I} {U : UFrame I} {x : Years K T} {m : T.Records}
variable {p : x.Buttons} {s : ℕ → ℕ} {r : Recipe U (x.lamp m) Z}
variable {k : Bool → XP.Narrow x}

local notation "joint" => m.station U t.face
local notation "showing" => z.program joint (desk m k) r
local notation "posted" => Slot (M := x.machine m) joint
local notation "prize" i:arg => Jackpot joint (x.viewer m) (salary z r k i) (z.xi i)
  (wetRoute z k U m i) (dryRoute t x U m (!i))

private theorem spring [Pot] (h : PairRoom z p s r k)
    (smooth : z.Smooth) {l} (rich : Placeable joint l)
    {S : (showing).Spots} (air : (showing).Airs S) (i) :
    prize i ∧ ((showing).wage i).Matches posted (Program.spots S i) := by
  have route := Pot.plan h.ready (bay_avenue h.sound i)
    h.live h.switching (h.backed i)
  have send : SlotPost joint posted := fun sl => sl
  have wet := air.wetTerms send i _ le_rfl trivial (fun _ _ a => a)
  have dry := air.dryTerms send i (!i) _ le_rfl
    (dryTurn h.ready.good (!i) (h.pos (!i)))
  exact route.spring booking_real (rich.reserves (x.viewer m) h.ready.xy.adjusted)
    (fee := z.xi i) (smooth i)
    (air.offer send i) wet dry

/-- Use an Era policy to earn treaty with invoice at absolute prices
(no rescaling). Carrier tested at slots at a rich marker. -/
theorem treaty_of_onAir [Pot] [Coast] (law : Cuisine.Terminus.Whistle)
    (h : PairRoom z p s r k) (smooth : z.Smooth) (policy : (showing).OnAir) :
    PairTreaty z r k 1 := by
  obtain ⟨S, air⟩ := policy
  have hs := h.ready.xy.adjusted
  obtain ⟨l, _, rich⟩ := Placeable.exists_final hs.stock
  have jump := spring h smooth rich air
  have earn : ∀ i, prize i := fun i => (jump i).1
  refine ⟨⟨fun i => (earn i).first, fun i => (earn i).second⟩, ?_, ?_, ?_⟩
  · intro i
    have rate : royalty z i 1 = z.xi i := funext fun _ => funext fun _ =>
      funext fun _ => one_mul _
    rw [rate]
    intro _ _ _ _ _ _ pose
    exact (earn i).charges pose
  · apply h.carrier law
    intro i q b b' Ω lease lease' cross w w₀
    obtain ⟨A, E, sl⟩ := tickets rich hs (x.machine m) lease.wide.1 w₀.le
    refine ⟨_, _, _, Quest.swell_slot sl, ?_⟩
    have send : SlotPost joint posted := fun sl => sl
    exact air.cross send (fun a => (jump a).2) i Ω q b b' lease lease' cross sl
  · apply h.capacity law
    intro i q b b' Ω δ lease lease' allow w w₀
    obtain ⟨A, E, sl⟩ := tickets rich hs (x.machine m) lease.wide.1 w₀.le
    refine ⟨_, _, _, Quest.swell_slot sl, ?_⟩
    rw [one_mul]
    have both := sup_le_sup (air.covers lease sl Ω) (air.covers lease' sl Ω)
    exact ((len _).sb_mono both).trans (air.capacity lease lease' sl Ω δ allow)

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
