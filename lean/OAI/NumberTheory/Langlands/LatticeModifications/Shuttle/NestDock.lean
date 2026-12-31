module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Nest
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Lantern
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Secures
import OAI.NumberTheory.Langlands.Price.Continuation
import Mathlib.Analysis.Convex.PathConnected
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quay
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Winter
import OAI.NumberTheory.Langlands.Probe.Angles

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

/-!
## Form a detector nest
-/

@[expose] public section

open PIT _root_.CategoryTheory DG _root_.Filter Emission Probe

namespace Nest

variable [MintLaw] [PricingAPI] [PrismLaw] [MoritaLaw] [CoinLaw]

lemma crow {G : Graph} {σ ι : Type} [Fintype σ] {d : σ → ℕ}
    {L : Lab ι} {s : Lab.Stencil σ ι} {H : Heart}
    {R : Roll G (Line ℚ d) H.C}
    (high : R.High) (c : s.Covers L)
    {V : Lab.Venue L} {b : ℕ} (bench : V.P.Bench b)
    {g : G.Rep V.C.Obj} (h : V.Feeds (H := H) g s R 1) :
    (∃ r : Scan g R, Crow.Shows r (probeHigh d)) ∧
      Bight (fun z : L.tube => V.P.price z) g := by
  obtain ⟨Y, y⟩ := MintLaw.rich H
  obtain ⟨j,k,⟨a⟩⟩ := h.feeds_one y.toGood
  have shine := k.shines bench
  refine ⟨⟨_, Crow.shows a high shine c y.toGood⟩, fun u v => ?_⟩
  obtain ⟨z,hz,t⟩ := shine.tiny y.metal c (fun i : Bool => g.obj (cond i u v))
    (fun _ => Light.lit a y.metal high _) (e := 1/2) (by norm_num)
  refine ⟨⟨z,hz⟩, _, (t true).1, ?_⟩
  rw [show -(1/2 : ℝ) + 1 = 1/2 by norm_num]
  exact (t false).2

open Supply
variable [DayLaw] [CastLaw] [CanvasLaw] [Test.RFLaw] [Bare.Hand] [Forge.DialLaw]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    [Serre.Available.{0}]
    (x : Years K T) (U : UFrame I) (m : T.Records) (F : Face)
    (p : x.Buttons) (s : ℕ → ℕ)

abbrev make : Nest K T (Line ℚ (F.degrees s)) :=
  ⟨x,U,m,F,(x.anchor p s F m).ruler, probeHigh (F.degrees s)⟩

variable {x U m F p s}

lemma makes {d} (h : x.Age U p s d F m) :
    (make x U m F p s).Valid := by
  let n := make x U m F p s
  have c : n.ruler.Calibrated n.bill.edict (F.window F) := h.anchor.calibrated
  have prod : n.bill.Production F.cone (F.light s) := h.prod
  have high : n.roll.High := prod.high c.pencil (by
    rw [F.window_route, Face.route_self]
    exact Lab.Route.Enters.of_maps fun _ hz => prod.inside hz)
  obtain ⟨b,bench⟩ := (h.lights .direct).staffed.bound
  obtain ⟨signal,bight⟩ := crow high F.window_covers (V := n.venue) bench
    (g := n.g) (prod.feeds .direct c)
  exact {
    accept := c.accepts
    hinge := ⟨rfl, h.scenery.regionSeed, .of_forall (fun i => (h.lamp i).rich)⟩
    signal := signal
    bight := bight
    stocked := ⟨_,prod.toStocked⟩
    card := fun swarm => Bare.Hand.bounded h.dock swarm
  }

end Nest

end

/-!
## Cashout for whole-scripts: sealing + roundtrips for opposite faces

Assembly criterion for TicketLaw.
-/

@[expose] public section

open _root_.CategoryTheory DG PIT Supply Lab

private lemma connected {ι : Type} (L : Lab ι) : IsPreconnected L.tube := by
  apply Convex.isPreconnected
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb _
  change L.Pos (im _)
  rw [map_add, map_smul, map_smul]
  exact L.add (L.smul ha hx) (L.smul hb hy)

lemma runs {ι : Type} {L : Lab ι} {C D : DGCat.{0}} [Stable D]
    {P : (ι → ℂ) → Price D.triCat} (cont : ContinuousOn P L.tube)
    (dc : ∀ z : L.tube, (P z).DirectComplete)
    (j : Enh C D) (z w : L.tube) :
    (P z).Pres j = (P w).Pres j := by
  suffices ∀ s t : L.tube, (P s).Pres j ≤ (P t).Pres j from (this z w).antisymm (this w z)
  intro s t X p
  obtain ⟨_,h⟩ := Price.exists_close (connected L) cont s.2 t.2
  have e : (P s).MapBounded (P t) D.eta.h := by rw [DGCat.eta_h]; exact h.mapBounded
  have q := Price.StrongSeq.comp p (dc s) e
  rw [DGCat.Obj.eta_comp] at q
  exact q

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M} {K : Graph}

abbrev flick (V : H.st.F.cone.Venue)
    (x : (H.grove.graph.box K).Rep V.C.Obj) : Scene H.st.F.cone :=
  ⟨V, _, x⟩

/-- Whole+faces from a sealed/j foliation with advancement and sweeps. -/
theorem festoon [RoofLaw] {V : H.st.F.cone.Venue}
    {x : (H.grove.graph.box K).Rep V.C.Obj} {i : K.Obj} {s : ℕ → ℕ}
    (cont : ContinuousOn V.P.price H.st.F.cone.tube)
    (dc : ∀ z : H.st.F.cone.tube, (V.P.price z).DirectComplete)
    (hinge : Hinged H v)
    (rest : RestEdge x)
    (read : ReadsRaw (x.row i) (engrave H v (x.row i)))
    (sealed : Price.Sealed (fun z : H.st.F.cone.tube => V.P.price z) (engrave H v (x.row i)))
    (adv : ∀ {z}, z ∈ H.st.F.cone.tube → Advances (V.P.price z) (engrave H v (x.row i)))
    (sw : ∀ {A : Face} (sub : A ⊆ H.st.F) {ζ z}, A.slots = H.st.F.slots →
      ζ ∈ A.cone.tube → V.P.Redeems (A.route H.st.F ζ) z →
      ∀ B, Sweeps B sub (V.P.price z) (engrave H v (x.row i)) (cost s ζ)) :
    Souvenir H v V x i s := by
  have : Nonempty H.st.F.cone.tube := (Scene.tube_nonempty _).to_subtype
  have all {z} (hz : z ∈ H.st.F.cone.tube) : Whole (V.P.price z) (engrave H v (x.row i)) := by
    refine whole (A := H.st.F) ⟨fun _ => 0, fun _ => 1, fun _ _ => one_pos⟩
      (by rfl) _ dc (runs cont dc _) sealed (fun t => adv t.2) ?_ ⟨z,hz⟩
    exact fun t => ⟨_, sw _ rfl t.2 (by rw [Face.route_self]; exact .self t.2) _⟩
  refine ⟨hinge, rest, read, all, ?_⟩
  intro A sub ζ z hs hζ hz
  exact Sweeps.goal (sw sub hs hζ hz) (dc ⟨_,hz.mem⟩) (adv hz.mem) (all hz.mem)

variable [Subsingleton K.Obj] [SealLaw] [MoritaLaw]
  {V : H.st.F.cone.Venue} {x : (H.grove.graph.box K).Rep V.C.Obj} {i : K.Obj}

theorem sealed_flick (ready : (flick V x).Ready) (hinge : Hinged H v)
    (rest : RestEdge ((flick V x).gen .direct))
    (b : Bight (fun z : H.st.F.cone.tube => ((flick V x).sec .direct).P.price z)
      (((flick V x).gen .direct).row i))
    {j : Enh (cpx (Raw H v)) ((flick V x).sec .direct).C}
    (r : ReadsRaw (((flick V x).gen .direct).row i) j) :
    Price.Sealed (fun z : H.st.F.cone.tube => ((flick V x).sec .direct).P.price z) j := by
  rw [show (fun z : H.st.F.cone.tube => ((flick V x).sec .direct).P.price z) =
    ((flick V x).seal .direct).price from funext fun z => (flick V x).price_eq .direct z.2] at b ⊢
  exact secures hinge (Scene.tube_nonempty _).to_subtype (ready.spec .direct) i rest b r

end

/-!
## Ticket given lot action in a nest
-/

@[expose] public section

open _root_.CategoryTheory DG Emission Supply PIT

namespace Nest

variable [DayLaw] [SealLaw] [RoofLaw] [Winter]

section

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {L : Type} [SmallCategory L]
variable [Serre.Available.{0}] (n : Nest K T L)

def AdvancesLots : Prop := Lot.Rises n.j

def SweepsLots : Prop :=
  ∀ (A : Face), A ⊆ n.F → A.slots = n.F.slots →
    ∀ P θ, Climate n.j A P θ → P.DirectComplete → ∀ B : Crate A, Lot.Floats n.j P B θ

/-- Combine lot criteria with Winter and valid nest to get generation. -/
theorem deliver {p s d} (h : n.Valid) (g : n.x.Age n.U p s d n.F n.m)
    (r : AdvancesLots n) (f : SweepsLots n) :
    n.x.Gift n.U n.F n.m s := by
  have lights := g.lights .direct
  obtain ⟨_,b⟩ := lights.staffed.bound
  have comp : ∀ z, (n.prices z).DirectComplete :=
    fun z => (lights.ready.complete .direct z.property).direct (by trivial)
  change Souvenir n.H n.v n.venue n.g (0 : Idle) s
  refine festoon b.cont comp h.hinge h.rest h.read ?_ ?_ ?_
  · apply sealed_flick lights.ready h.hinge h.rest _ h.read
    intro a u
    exact h.bight (n.path.obj a) (n.path.obj u)
  · exact fun z => Lot.Rises.advances r h.hinge.bank (comp ⟨_,z⟩)
  · intro A sub ζ z slots hw hz B
    have clim := Winter.snow g h.hinge h.read _ sub slots ζ z hw hz
    have : n.H.st.U.CI := ⟨_,g.decks.growing⟩
    change Sweeps B sub (n.prices ⟨_,hz.mem⟩) n.j _
    refine Lot.Floats.sweeps (f _ sub slots (n.prices ⟨_,hz.mem⟩) _ clim (comp _) B) h.hinge.bank sub ?_
      (comp ⟨_,hz.mem⟩)
    intro x y xy
    -- Same right-end angle antitonicity as Probe.Slippage.
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Probe.angle_antitone (hw i) (Rat.cast_le.mpr (xy _)))
        (Nat.cast_nonneg _)

end

variable [MintLaw] [Probe.PricingAPI] [PrismLaw] [CoinLaw]
  [CastLaw] [CanvasLaw] [Test.RFLaw] [Bare.Hand] [Forge.DialLaw]

theorem ticket
    (ride : ∀ {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {L : Type} [SmallCategory L]
      [Serre.Available.{0}] (n : Nest K T L) {p s d},
      n.Valid → n.x.Age n.U p s d n.F n.m → AdvancesLots n ∧ SweepsLots n) :
    TicketLaw :=
  ⟨fun h =>
    let r := ride _ (makes h) h
    deliver _ (makes h) h r.1 r.2⟩

end Nest

end

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
