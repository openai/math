module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Convoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Horizontal
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.OneMark
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Car.CacheTransfer
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Rider.Ready.Pollen
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Static

/-!
Wager carried by all car changes.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face}
open Cache.Freight

variable {c : Rider x U m Y}

lemma Staffed.bright (s : Staffed x U m X) : Bright (x.lamp m) := by
  obtain ⟨_, _, _, ag⟩ := s
  exact ag.lamp

lemma Staffed.port (s : Staffed x U m X) {p w y a} (h : Wave x U m X p w y a) :
    Port U X.slots p := ⟨Wave.stays h, trim s.bright (s.fits h)⟩

lemma Rig.harbor (r : Rig c) : Harbor U c.M r.X.slots Y.slots := ⟨r.lot.solo, r.lot.graft.slots⟩

namespace Car
variable {r : Rig c} {w u : Qty} {a b : ℝ}

variable (r) in
abbrev atCar (p : Batch c.M.N) (y : I → Qty) (v : c.V) : Car r := ⟨p, y, v⟩

variable [Serre.Available.{0}]
variable (z : Wager c r.Z (w + u))
variable {p q : Batch c.M.N} {y y' : I → Qty} {v v' : c.V}

lemma change_left (s : Wave x U m r.X p w y a) (s' : Wave x U m r.X q w y' a)
    (bloom : c.Bloom u b v) (le : ∀ᶠ i in U.f, y i ≤ y' i)
    (f : Tape c.M p q) (uses : f.Uses U c.hedge.region) (iso : (mealMap U c.p f).IsIso) :
    z.wins (atCar r p y v).gate ↔ z.wins (atCar r q y' v).gate := by
  have uses' (d) : (static d f v.box).Uses U c.hedge.region := by
    cases d
    · exact uses.wr _
    · exact uses.wl _
  refine exchange (p := atCar r p y v) (q := atCar r q y' v) (f := static r.side f v.box) ⟨s, bloom⟩ ⟨s', bloom⟩ ⟨uses' r.side, .of_forall fun _ => le_rfl⟩ le ?_ z
  intro t pt tp _
  have eq : (atCar r p y v).topTape (atCar r q y' v) (static r.side f v.box) t.box =
      static r.side f (c.stack v t.box) := by
    dsimp only [atCar, topTape, jointUp]
    rw [← shuffle_p, Rib.rewind_band_seq]
  rw [eq]

  exact r.harbor.static_iso (r.lot.left.port s)
    (r.lot.right.port (bloom.wave_test r.ready pt tp)) r.lot.left.bright _ (r.lot.left.port s') iso

lemma change_right (s : Wave x U m r.X p w y a)
    (g : c.Bloom u b v) (g' : c.Bloom u b v')
    (f : c.hedge.Arrow v v') (vac : c.Vacuum f.shoot) :
    z.wins (atCar r p y v).gate ↔ z.wins (atCar r p y v').gate := by
  have uses : f.shoot.tape.Uses U c.hedge.region := f.legal.supports.mono fun _ h _ _ => h
  have uses' (d) : (dyn d p f.shoot.tape).Uses U c.hedge.region := by
    cases d
    · exact uses.wl _
    · exact uses.wr _
  refine exchange (p := atCar r p y v) (q := atCar r p y v')
    (f := dyn r.side p f.shoot.tape) ⟨s, g⟩ ⟨s, g'⟩ ⟨uses' _, f.legal.width⟩
    (.of_forall fun _ => le_rfl) ?_ z
  intro t pt tp tq
  have eq : (atCar r p y v).topTape (atCar r p y v') (dyn r.side p f.shoot.tape) t.box =
      dyn r.side p (c.step f.shoot t.box) := by
    dsimp only [atCar, topTape, jointUp]
    rw [← shuffle_v, Rib.rewind_band_seq]
  rw [eq]
  exact r.harbor.dyn_iso (r.lot.left.port s)
    (r.lot.right.port (g.wave_test r.ready pt tp)) r.lot.left.bright _
    (r.lot.right.port (g'.wave_test r.ready pt tq)) (vac.tests pt tp)

public theorem Fit.wins_iff [Horizontal] [TowKit]
    {i j : Car r} (h : i.Fit w u a b) (k : j.Fit w u a b) :
    z.wins i.gate ↔ z.wins j.gate := by
  calc
    _ ↔ z.wins (atCar r j.box j.year i.v).gate :=
      r.lot.left.travel r.lot.left.scenery.regionSeed h.wave k.wave
        (fun p y => z.wins (atCar r p y i.v).gate)
        (fun s s' => change_left z s s' h.bloom)
    _ ↔ _ :=
      r.ready.bridge h.bloom k.bloom
        (fun v => z.wins (atCar r j.box j.year v).gate)
        (fun g g' => change_right z k.wave g g')

end Car
end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
