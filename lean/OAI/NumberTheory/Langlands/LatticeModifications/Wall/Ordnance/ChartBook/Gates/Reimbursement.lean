module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Readout
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Gates.CabinChamber
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Hear
public import OAI.NumberTheory.Langlands.LatticeModifications.Cinema

/-!
# Reimbursement on earlier paid sections

Want a price reading, working with a section at an earlier paid
system? We can lift it, recovering the reading through any sufficiently
high system at this station, or even through joint excursions pricing that
bill along with others.

In particular we can do this for an arithmetic cycle measurement: a
Wall calculation can be used to recover measurements on such earlier paid
sections from chamber L (or R). This is in addition to the use of that
Wall calculation to recover measurements even on bare, horizontal-only
sections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Gates

open Lab PIT Emission Supply Teller _root_.Filter _root_.Topology Euler Film
open scoped CoeffNorm DepthModule

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {F : Face} {I : Type} {K : Ac.{0}} [Tensor K]
  {T : Theme I} {x : Years K T} {p : x.Wide} {m : T.Records} {U : UFrame I}
  {b : x.Buttons} {j : ℕ → ℕ} [Serre.Available.{0}]
  {B : A.ChartBook F} {G : B.Gates U p m} {X Y : A.Rig}

/-- Earlier paid section which wants to recover the price reading. -/
structure Guest (G : B.Gates U p m) (X : A.Rig) where
  active : B.shelf.Active X
  w : Plank (B.q X).ι
  runway : (B.q X).Runway w
  horizontal : (B.q X).dir.old.Safe (orthant F) w.cone
  c : Seal.Mode
  obj : (((G X).concourse w).sec c).C.Obj

variable [Deposit.TowerLaw] [Berth.HangarLaw] [BookLaw] [SealLaw]
  (h : G.Linked b j) (s : Guest G X)

namespace Guest

abbrev request (z : (B.q X).ι → ℂ) (l : List ((B.q X).ι → ℝ)) : CabinRequest G X :=
  { s with point := z, derivatives := l }

abbrev queries (s : Guest G X) (j : ℕ → ℕ) (z l) :=
  (s.request z l).family j

/-- The price polynomial, on all the earlier paid variables. -/
def answer (s : Guest G X) (j : ℕ → ℕ) (u : B.Prices) :=
  refund (s.queries j) u

abbrev fare (z) := (((G X).concourse s.w).sec s.c).P.fare z s.obj

end Guest

namespace Linked

variable [ScanAPI R] [MintLaw] [Price.InitialAPI] [TillLaw]
  (a : A.Body) (g : B.Scaffold)
  {d : B.shelf.Active Y} (i : B.Rung s.active d) (y : (G Y).berth.Coin)

/-- Chamber paid reading at any such rung. Via a ticket sale. -/
abbrev office :=
  (h.journey i).airway.office s.w y

include h a g

theorem recovers {V} (e : (h.office s i y).Ferries s.c 1 s.obj V)
    {n : ℕ} (eqp : y.till.Equipped n)
    {u : B.Prices} (hi : Refundable u Y) :
    Pays (s.queries j) u ∧
    Tendsto (fun k => watch i.leg.map.route (checkOut d (parchment eqp (V k)) u))
      UFrame.omega.f (𝓝 (s.answer j u)) := by
  refine hi.restore (fun z l => h.perch _ a g)
    (fun z l => h.in_family _ i y) _ _ ?_
  intro t et
  have Y := h.journey i
  have k := (Y.view _ s.runway y s.c).watch_limit e (Y.whole rfl s.horizontal et)
  rw [Complex.ofReal_one, one_smul] at k
  exact ⟨(h.office s i y).film s.c (F.light j) s.obj t, fun _ _ => rfl, k⟩

/-- Direct ticket lifts, earning all refundable bills. -/
theorem restores {n : ℕ} (eqp : y.till.Equipped n) :
    ∃ V : ℕ → y.till.home.C.Obj,
      (h.office s i y).Ferries s.c 1 s.obj V ∧
      (∀ z ∈ s.w.cone.ctube, Tendsto (fun k => y.till.home.P.fare
        (i.leg.map.route z) (V k)) UFrame.omega.f (𝓝 (s.fare z))) ∧
      ∀ u, Refundable u Y →
        Tendsto (fun k => watch i.leg.map.route (checkOut d (parchment eqp (V k)) u))
          UFrame.omega.f (𝓝 (s.answer j u)) := by
  have t := (h.journey i).view _ s.runway y s.c
  obtain ⟨V,e⟩ := t.ferries s.obj
  refine ⟨V,e,fun z hz => ?_,fun u hi => (h.recovers s a g i y e eqp hi).2⟩
  have p := t.fare e hz
  rw [one_smul] at p
  exact p

include i

/-- At this chamber rung, any evaluation/derivative through one
capped meter, for all refundable prices. -/
theorem bills [Collapse.RateTheorem]
    (z : (B.q X).ι → ℂ) (r : List ((B.q X).ι → ℝ)) :
    ∃ M : Meter (B.q Y),
      (∀ u, Refundable u Y → runeAt z r (s.answer j u) = record d u M) ∧
      ∀ w radius aspect scale, PriceBox (B.q X) w z r radius aspect scale →
        w ∈ s.w.cone.ctube →
        ∀ t, M.Cap t radius
          (rateCap t r.length (F.light j) radius aspect scale * (s.fare w).m) := by
  have t := h.at_gate d
  let y := t.cash
  have eqp := (t.apron t.fits.healthy.runway).flights.equipped y
  have mem := h.in_family (s.request z r) i y
  refine ⟨h.at_rig (s.request z r) i y,fun u hi => ?_,
    fun _ _ _ _ box ok t => h.cap (s.request z r) box ok t mem⟩
  obtain ⟨_,e,-⟩ := h.restores s a g i y eqp
  exact ((h.recovers s a g i y e eqp hi).1 z r).trans
    (hi _ (h.perch (s.request z r) a g) _ _ mem).symm

variable {S' : Shape R} {A' : Ordnance S'}
  {F' : Face} {B' : A'.ChartBook F'} {f : Chord A F A' F'}
  {m' : T.Records} {G' : B'.Gates U p m'} {Y' : A'.Rig}
  {d' : B'.shelf.Active Y'} (l : Freighter f d d')
  (k : (G Y).Hear (G' Y') b j l.map 1)

include k

/-- Even after travel (fare and price earnings). -/
theorem arrives (y' : (G' Y').berth.Coin) {n : ℕ} (eqp : y'.till.Equipped n) :
    ∃ v : Filter y'.till.home.C.Obj, v.NeBot ∧
      (∀ z ∈ s.w.cone.ctube,
        Tendsto (y'.till.home.P.fare (l.map.route (i.leg.map.route z))) v (𝓝 (s.fare z))) ∧
      ∀ u u', Refundable u Y → record d' u' = l.paidMore (record d u) →
        Tendsto (fun Z => watch (l.map.route.comp i.leg.map.route)
          (checkOut d' (parchment eqp Z) u')) v (𝓝 (s.answer j u)) := by
  let y := k.source.cash
  have t := h.journey i
  obtain ⟨v, vb, fare, e⟩ := t.overhear k s.runway y y' s.c s.obj
  rw [one_mul] at e fare
  refine ⟨v,vb,fun z hz => ?_,fun u u' hi sq => ?_⟩
  · specialize fare z hz
    rw [one_smul] at fare
    exact fare
  · refine (hi.arrive (fun z l => h.perch (s.request z l) a g)
      (fun z l => h.in_family (s.request z l) i y)
      _ _ l sq ?_).2
    intro b eb
    have p := e b (t.whole rfl s.horizontal eb)
    rw [Complex.ofReal_one, one_smul] at p
    exact ⟨(h.office s i y).film s.c (F.light j) s.obj b, fun _ _ => rfl, p⟩

end Linked
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Gates
