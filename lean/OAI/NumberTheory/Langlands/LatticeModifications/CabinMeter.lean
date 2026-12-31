module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Itinerary

import OAI.NumberTheory.Langlands.LatticeModifications.HatchStadium

/-!
# The cabin meter

The price of the movie through the itinerary. In particular,
in a chamber (same face) we buy a whole meter at the destination.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab Wall PIT Film

namespace Direction

open scoped NNRat

variable {σ κ : Type} {L : Lab σ} {M : Lab κ} {d : Direction M}
  {p : Route σ d.desk.ι}

/-- All eligibility at a desk persists for issuance at a new cabin
that still admits the old prices. -/
theorem Eligible.cabin {s} (h : d.Eligible s)
    {q : Route κ σ} (k : q.Safe M L) (e : p.comp q = d.old) :
    (d.cabin L p).Eligible s := by
  rcases h with ⟨t,r,y,h,c⟩
  rw [← e] at c
  exact ⟨t,r,q.vec y,k.nn h,⟨c.sound,c.pos,c.nn,c.budget⟩⟩

lemma cabin_equipped [Module ℚ≥0 d.desk.E] {S : Till d} {n : ℕ}
    (e : S.Equipped n) (v : (S.cabin L p).Ready n) :
    @Till.Equipped _ _ _ (S.cabin L p) (inferInstanceAs (Module ℚ≥0 d.desk.E)) n := by
  let : Module ℚ≥0 (d.cabin L p).desk.E := inferInstanceAs (Module ℚ≥0 d.desk.E)
  exact ⟨v,e.v_smul,e.flat,e.apart,e.thin⟩

end Direction

namespace Teller.Deposit

open Emission Supply Wall.Ordnance
open scoped NNRat

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {x : Years K T}
  {U : UFrame I} {p : x.Wide} {b : x.Buttons} {j : ℕ → ℕ}
  {R R' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'}
  {F G : Face} {m n : T.Records} {P : Counter S F} {Q : Counter S' G}
  {D : Deposit (m.station U F) (x.wide p m) P}
  {E : Deposit (n.station U G) (x.wide p n) Q}
  {f : Counter.Map P Q} {r : ℝ}
  {w : Plank P.ι}

abbrev Airway.reading (a : D.Airway E f) (y : E.berth.Coin)
    (j : ℕ → ℕ) (w : Plank P.ι) (c : Seal.Mode) :=
  (a.office w y).film c (G.light j)

namespace Itinerary

variable [TowerLaw] [Berth.HangarLaw] [BookLaw] [SealLaw]
  (i : D.Itinerary E b j f r) (u : P.Runway w) (y : E.berth.Coin) (c : Seal.Mode)

include i u

theorem bound [TillLaw] [Collapse.RateTheorem] {v t R z x₀ l M a s}
    (e : (Q.dir.cabin w.cone f.route).Eligible s)
    (hz : z ∈ w.cone.ctube)
    (o : Q.dir.Cheap s t R (f.route.vec v))
    (d : Box P.cone v R z x₀ l M a) (X) :
    ‖runeAt x₀ l (i.airway.reading y j w c X s)‖ ≤
      rateCap t l.length (G.light j) R M a * (((D.concourse w).sec c).P.fare z X).m := by
  have p := i.airway.incl.pass i.airway.left i.airway.right
  have eq := (i.tgt.apron i.airway.right.runway).flights.equipped y
  let : Module ℚ≥0 Q.dir.desk.E := inferInstanceAs (Module ℚ≥0 Q.E)
  let : Module ℚ≥0 (Q.dir.cabin w.cone f.route).desk.E := inferInstanceAs (Module ℚ≥0 Q.E)
  have h := i.view w u y c
  exact h.value e (Direction.cabin_equipped (L := w.cone) (d := Q.dir) (p := f.route) eq h.valid.toReady) hz
    ⟨o.sound,o.pos,o.nn,o.budget⟩ (d.map p.finance p.at_zero) X

omit i u [TowerLaw] [Berth.HangarLaw] [BookLaw] [SealLaw] in
lemma face_vec (k : D.Airway E f) (eq : F = G) :
    f.route.vec (P.dir.old.vec 1) = Q.dir.old.vec 1 := by
  subst G
  have p := k.incl.pass k.left k.right
  have e := p.through
  rw [Face.route_self] at e
  exact congrArg (fun t => t.vec 1) e

omit u [TowerLaw] [Berth.HangarLaw] [BookLaw] [SealLaw] in
theorem whole (eq : F = G) (k : P.dir.old.Safe (orthant F) w.cone)
    {s} (e : Q.dir.Eligible s) : (Q.dir.cabin w.cone f.route).Eligible s := by
  subst G
  have a := i.airway
  have f := (a.incl.pass a.left a.right).through
  rw [Face.route_self] at f
  exact e.cabin k f

variable (eq : F = G) (k : P.dir.old.Safe (orthant F) w.cone)

/-- In a chamber, for prices coming from any such earlier runway,
we have meters at every reachable rig. -/
def meter
    (i : D.Itinerary E b j f r) (u : P.Runway w) (y : E.berth.Coin)
    (eq : F = G) (k : P.dir.old.Safe (orthant F) w.cone)
    (c : Seal.Mode) (X : ((D.concourse w).sec c).C.Obj)
    (x₀ : P.ι → ℂ) (l : List (P.ι → ℝ)) : Meter Q where
  eval s := runeAt x₀ l (i.airway.reading y j w c X s)
  blend h h' h'' d := by
    have a := (i.view w u y c).blend X (i.whole eq k h) (i.whole eq k h') (i.whole eq k h'') d
    unfold Airway.reading
    rw [a,map_add,map_smul]
    rfl

theorem cap [TillLaw] [Collapse.RateTheorem]
    {R z x₀ l M a} (d : PriceBox P z x₀ l R M a) (hz : z ∈ w.cone.ctube) (X t) :
    (i.meter u y eq k c X x₀ l).Cap t R
      (rateCap t l.length (G.light j) R M a * (((D.concourse w).sec c).P.fare z X).m) := by
  intro s h
  refine i.bound u y c (i.whole eq k ?_) hz
    (v := P.dir.old.vec 1) ?_ ⟨d.unit,d.aspect,d.ok,d.lower,d.point,d.asks⟩ X
  · exact h.eligible (orthant_nn.mpr fun _ => zero_le_one)
  · rwa [face_vec i.airway eq]

end Itinerary

end Teller.Deposit

namespace Wall.Counter

variable {R : Roster} {S : Shape R} {F : Supply.Face} {P : Counter S F}

/-- Any compact family in open chamber prices at an earlier rig.
A runway as used for the meters above. -/
theorem Healthy.fly_zone (p : P.Healthy) {K} (h : IsCompact K) (s : K ⊆ P.cone.tube) :
    ∃ w, P.Runway w ∧ P.dir.old.Safe (orthant F) w.cone ∧ K ⊆ w.cone.tube := by
  obtain ⟨v,q,o,k⟩ := Plank.tube_cover h s
  refine ⟨P.footing ⊔ v, p.runway.sup (o.mono fun _ g => p.gold_live (p.pos.mp g)),
    ?_, fun z e => q.pos_le_of_le le_sup_right _ (k e)⟩
  have l : (Route.id _).Enters P.footing.cone (P.footing ⊔ v).cone :=
    Route.Enters.of_maps (fun _ e => P.full_footing.pos_le_of_le le_sup_left _ e)
  exact l.toSafe.comp P.safe_footing

end Wall.Counter

end OAI.NumberTheory.Langlands.LatticeModifications
