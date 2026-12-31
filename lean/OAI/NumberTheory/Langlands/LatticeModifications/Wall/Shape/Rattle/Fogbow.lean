module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Brume.Pulpit
import OAI.NumberTheory.Langlands.AG.Separated

/-!
# The perturbed cylindrical exchange roof
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {o : r.Spark A} {m : ℕ}
  {M : Model (Layer.plain S m) A.T} {F : R.Alg}

namespace Airlock

variable (c : r.Airlock A M)

/-- The perturbed exchange chart. -/
def brume : r.Brume A M where
  U := c.bed
  site := c.site
  y := c.visitor ≫ c.y

/-- Also presents full old data, if desired. -/
def before : c.brume.U ⟶ S.atlas ⊤ := c.visitor ≫ c.x

lemma visitor_over (u : c.brume.U F) :
    c.over.app (c.visitor.app u) = (idle M).app (c.site.app u) := u.2.symm

lemma visitor_t (u : c.brume.U F) :
    c.t.app (c.visitor.app u) = c.brume.t.app u := by
  unfold t
  rw [comp_app, visitor_over]
  rfl

lemma visitor_q (u : c.brume.U F) :
    A.T.nudge A.N 0 (c.t.app (c.visitor.app u)) (c.error.app (c.visitor.app u)) =
      c.brume.q.app u := by
  rw [visitor_t,error,comp_app,visitor_over]
  exact A.T.nudge_margin ..

variable {c}

lemma Good.brume_old (h : c.Good o) (u : c.brume.U F) :
    (S.forget le_top).app (c.before.app u) = c.brume.x.app u := by
  erw [before,comp_app,h.left, visitor_over]; rfl

lemma Good.brume_joins (h : c.Good o) (u : c.brume.U F) :
    r.Joins (c.brume.q.app u) (c.before.app u) (c.brume.y.app u) := by
  rw [← c.visitor_q]; exact h.joins _

lemma Good.opened [ChartedAPI R.k] (h : c.Good o) (v : o.Valid)
    (room : Ballroom M) : c.brume.Opened where
  affine := by
    have he : Affine (idle M ≫ prod.fst) := room.pipe
    exact ((he.of_comp room.pipe.separated).pb_snd _).isAffine h.affine
  blows := (h.broad.blows h.charted room.total.charted).base (pb.isPullback ..).flip
  joins u := by rw [← h.brume_old]; exact (h.brume_joins u).forget le_top
  spaced u hr := by
    rw [← c.visitor_q]
    apply v.spaced (h.kindled _)
    rwa [visitor_t]

lemma Good.floods (h : c.Good o) : c.brume.Floods := by
  intro F z p hp
  refine (h.cover ((idle M).app z) p hp).mono ?_
  rintro C f ⟨u,hu⟩
  exact ⟨⟨(_,u), ((idle M).naturality f z).trans hu.symm⟩,rfl⟩

end Airlock
namespace Beacon

variable (b : Beacon o) {n j : ℕ}

/-- Presentation at level m. -/
def fog (h : 1 ≤ m) := (b.air h).brume

/-- Also over model at lower level n. -/
def veil (h : 1 ≤ n) (i : n ≤ m) :=
  (b.fog (h.trans i)).slide (b.M.stair h i)

lemma flex (h : 1 ≤ m) : (b.M.spool h).Flex A.N := (b.loose h).flex

lemma floods (h : 1 ≤ m) : (b.fog h).Floods := (b.good h).floods

variable [ChartedAPI R.k]

lemma opened (h : 1 ≤ m) : (b.fog h).Opened :=
  (b.good h).opened b.sound.valid (b.room h)

lemma charted (h : 1 ≤ m) : Charted (b.fog h).U :=
  ((b.opened h).blows.on (b.room h).total.charted).1

lemma veil_opened (h : 1 ≤ n) (i : n ≤ m) : (b.veil h i).Opened :=
  (b.opened _).slide _ (b.blows ..) (by exact_mod_cast i)
    (fun _ z => congrArg (fun f => Hom.app f z) (b.M.stair_square h i).w)

variable [LandAPI S]

/--
Perturbed roof arrow law: through a common model level n and with
loss 3 on the target. Applicable to all tag errors; hence also
after any substitution. -/
theorem fogbow (h : 1 ≤ n) (i : n ≤ m) (l : n ≤ j)
    {s : (b.M.spool h).FlexLift A.N}
    {u : (b.veil h i).U F} {v : (b.veil h l).U F} {a}
    (link : (b.veil h i).Link (b.veil h l) s u v a)
    {k : ℕ∞} (e : k+1+2 ≤ n) :
    ∃! w, r.Pitch ((b.veil h i).q'.app u) (Actor.lower (le_self_add.trans e) a)
      (((b.veil h i).showAt (k+1)).app u)
      (((b.veil h l).showAt (k+1)).app v) w :=
  link.transport (b.room h) (b.veil_opened ..) (b.veil_opened ..) e

end Beacon

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
