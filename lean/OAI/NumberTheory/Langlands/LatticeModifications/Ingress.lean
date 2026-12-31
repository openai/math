module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Nexus
public import OAI.NumberTheory.Langlands.LatticeModifications.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Brunch

/-!
# Absolute and moving ingress to a plate

Reusing the actual stove on a horizontal patch through a year move.
A candidate appointment need not already have Cheers
(such as `Age`) at source. It only needs

* passive ribbon passage over the relevant deck;
* schedule comparison at the epoch;
* width-angle Done, which by itself is a geometric credential;
* actual Hearth premises.

Thus first ingress to Cheers at admissible horizontal patches does
not assume advances between mature stars.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway

open WireSys Emission Filter Rush

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y Z : WireSys B.N} [Reamp.{0}]
variable {I J K : Type} {U : UFrame I} {V : UFrame J} {Z' : UFrame K}
variable [Serre.Available.{0}]
variable {h : Hallway M g} {d : RankDress X.op M}
  {w : J → Look M Y} {p : Route I J X Y} {b : U.Branch V}
open Lander Supply

variable (h d)

abbrev solo (I : Type) : Costume.Yearly g.costumer ((B.script S X).theme I) :=
  fun _ => h.actor (h.look d)

/-- Cheers at a horizontal appointment. -/
structure Bloom (D : Deck U) (A : ((B.script S X).theme I).Patch)
    (r : I → Schedule S.clock) : Prop where
  lights : Lights (B.fuel S) (h.solo d I) (fun _ => (h.look d).v) D A
  day : Sunlit (B.fuel S) (h.solo d I) (fun _ => (h.look d).v) D A r

variable {h d}

omit [Serre.Available] in
/-- Also the positive-volume fluidity component. -/
lemma Bloom.fluid [Vacuum.VacuumKit]
    {D : Deck U} {A : ((B.script S X).theme I).Patch} {r}
    (n : h.Bloom d D A r)
    {m} (a : A.OK D m) {f : Face} (ne : f.Nonempty) (cover : D.Covers f) :
    let x := h.years (fun _ : I => h.look d)
    ∃ vol, Positive U m.kit f m.scale (x.machine m).book (fun i => (x.lamp m i).cost) vol ∧
      ∀ w, f.White w → 0 < vol (fun i => (w i : ℝ)) := by
  obtain ⟨vol, h, w⟩ := n.day a ne cover
  exact ⟨_, h.toThermal.positive ne, w⟩

lemma Done.entertains (a : h.Done d b w p) :
    Entertains (h.solo d I) (fun _ => (h.look d).v) b
      (fun j => h.actor (w j)) (fun j => (w j).v) (h.shift d b w p).cable :=
  a.mono fun _ t => ⟨_, rfl, t.permit⟩

lemma Done.ready (a : h.Done d b w p) :
    (h.actor (h.look d)).Ready := by
  obtain ⟨_, t⟩ := a.exists
  obtain ⟨_, s, -⟩ := t.warm.shine
  exact s.toReady

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palace

open Filter Couture Lander ArithmeticIntersections Arith Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

theorem bloom [CableKit] (W : Palace S) {q : Nat.Primes} {e : (W.B.prime q).Eval}
    {X : WireSys W.bg.N} {d : RankDress X.op W.M}
    {h : (W.act q e).Polished} {l : S.Scope q}
    (c : ((W.act q e).plate h W.shop l).Cafe (W.bg.fuel S))
    (k : ((W.act q e).plate h W.shop l).Warm (W.bg.fuel S))
    {b : U.Branch V} {p : Route I J X (W.act q e).outpost.sys}
    {w : J → ℝ} (move : W.hall.Done d b (W.poster q e ∘ w) p)
    {D : Deck U} {A : ((W.bg.script S X).theme I).Patch}
    {r : I → Schedule S.clock} {u : ℝ} {y} {T : J → Terrain l y}
    {f} (season : Terrain.Season V f T) {g : Face} (fg : g ⊆ f)
    (wide : ∀ᶠ j in V.f, 1 ≤ w j)
    (under : D.Under g)
    (fuel : A.Fueled U (W.bg.fuel S) r)
    (pass : (W.hall.shift d b (W.poster q e ∘ w) p).cable.Passage b D A
      (((W.act q e).plate h W.shop l).film.patch T))
    (brief : Schedule.Briefing r b (fun j => (T j).sched) g u)
    (after : Terrain.Season.After f b T D.epoch) :
    W.hall.Bloom d D A r where
  lights := (k.hearth season wide).transfer (fun _ => move.ready) fg under fuel
    move.entertains pass brief after
  day := (c.day k season wide).transfer (fun _ => move.ready) fg under fuel
    move.entertains pass brief after

end OAI.NumberTheory.Langlands.LatticeModifications.Palace
