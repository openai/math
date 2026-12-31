module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Convoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.DockRights
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ReleaseUncorks
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeUncorks
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Drain
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production

/-!
Pilots turn raw joint motions into active arrows at a gate.
-/

@[expose] public section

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

namespace Car
variable {r : Rig c} {p q : Car r}
variable {w u w' u' : Qty} {a b : ℝ}

abbrev topTape (p q : Car r) (f : Tape c.M p.keel q.keel) (t) :
    Tape c.M (p.top t) (q.top t) :=
  jointUp r.side f c.t.batch t

structure Runs (p q : Car r) (f : Tape c.M p.keel q.keel) : Prop where
  uses : f.Uses U c.hedge.region
  le : ∀ᶠ i in U.f, p.v.year i ≤ q.v.year i

private lemma Fit.uncorks (h : p.Fit w u a b) : Ready U Y.slots p.box :=
  Tape.release_uncorks r.lot.solo r.lot.graft.slots (Wave.stays h.wave)

private lemma Fit.stays (h : p.Fit w u a b) : p.v.box.Stays U Y.slots :=
  (h.bloom.grown.parcel ()).toClear.stays

variable {f : Tape c.M p.keel q.keel}

private lemma pilots (h : p.Fit w u a b) (k : q.Fit w' u' a b)
    (s : p.Runs q f) : ∃ g : c.hedge.Arrow p.seat q.seat, Pilots r.side U f g.shoot := by
  obtain ⟨g, j, v⟩ := exists_pilots r.side (fun _ => ()) h.uncorks k.uncorks h.stays k.stays f
  refine ⟨⟨g, s.le, ?_, .of_forall fun _ => trivial⟩, j⟩
  exact Eventually.mono (v _ s.uses) fun _ t => t () ()

private lemma Fit.ranks (h : p.Fit w u a b) (k : q.Fit w u a b) :
    ∃ l, Ranks U p.seat l ∧ Ranks U q.seat l := by
  obtain ⟨vol, pos⟩ := r.lot.left.aboard.positive
  have rank {v : Car r} (j : v.Fit w u a b) :
       Ranks U v.seat (b * (a * vol (fun k => (w k : ℝ)))) := by
    exact (j.bloom.ranks.mul (j.wave.crest rfl pos)).congr fun _ =>
      (Bench.rank_tensor ..).symm
  exact ⟨_, rank h, rank k⟩

variable [Serre.Available.{0}]

private lemma square (h : p.Fit w u a b) (k : q.Fit w' u' a b)
    {g : Shoot c.M p.seat q.seat} (j : Pilots r.side U f g)
    {t} (pack : c.Pack t) (op : Y.White (p.v.width + t.tag.width)) (oq : Y.White (q.v.width + t.tag.width)) :
    mealMap U c.p (c.step g t.box) ≫ₐ mealMap U c.p (q.hoist t.box) =
    mealMap U c.p (p.hoist t.box) ≫ₐ mealMap U c.p (p.topTape q f t.box) :=
  meal_square (k.seat_ok pack oq) (h.top_ok pack op) (j.cube_up _ _).symm

private lemma plank_sq (h : p.Fit w u a b) (k : q.Fit w' u' a b)
    {g : Shoot c.M p.seat q.seat} (j : Pilots r.side U f g) :
    c.map g ≫ₐ q.gate.route = p.gate.route ≫ₐ mealMap U c.p (p.topTape q f c.y.box) := by
  have a := square h k j r.ready.tester h.bloom.white k.bloom.white
  have e : (c.y.sheet ()).box = c.y.box := rfl
  rw [e] at a; exact a

lemma moves (h : p.Fit w u a b) (k : q.Fit w' u' a b)
    (s : p.Runs q f) : p.gate.Moves q.gate (p.topTape q f c.y.box) := by
  obtain ⟨g, j⟩ := pilots h k s
  exact ⟨_, plank_sq h k j⟩

lemma exchange (h : p.Fit w u a b) (k : q.Fit w u a b)
    (s : p.Runs q f) (year : ∀ᶠ i in U.f, p.year i ≤ q.year i)
    (vac : ∀ {t}, c.Pack t → Y.White (p.v.width + t.tag.width) → Y.White (q.v.width + t.tag.width) →
      (mealMap U c.p (p.topTape q f t.box)).IsIso)
    (z : Wager c r.Z (w + u)) :
    z.wins p.gate ↔ z.wins q.gate := by
  obtain ⟨g, j⟩ := pilots h k s
  have width : p.v.width = q.v.width := add_right_cancel (h.bloom.width.trans k.bloom.width.symm)
  refine z.step h.good k.good h.deck_wave k.deck_wave ?_ _ ?_ g
    ⟨width, h.ranks k, ?_⟩ (plank_sq h k j)
  · filter_upwards [year, s.le] with i a b
    exact add_le_add a (add_le_add_left b _)
  · have v := vac r.ready.tester h.bloom.white k.bloom.white
    have e : (c.y.sheet ()).box = c.y.box := rfl
    rwa [e] at v
  · intro t pt wp
    change Y.White (p.v.width + _) at wp
    have wq : Y.White (q.v.width + t.tag.width) := by rwa [← width]
    refine Mor.IsIso.of_seq_left ?_ (k.iso pt wq)
    erw [square h k j pt wp wq]
    exact (h.iso pt wp).seq (vac pt wp wq)

end Car
end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
