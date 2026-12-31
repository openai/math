module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Animate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Job.Grip

/-!
# Automatic equivariance of lifts of equivariant maps
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R}

namespace Crewed

variable {X Y : Job R.toGround} {l m : ℕ∞}
  {q : X.space ⟶ S.inputs} {r : Y.space ⟶ S.inputs}
  {A : Reframe l q} {B : Reframe m r} {f : X.space ⟶ Y.space}
  {Z : Stage B}

abbrev rise (Z : Stage B) : Y.Lift :=
  ⟨_, Z.map⟩

lemma eqvt_lift
    (xs : (playbill A).job.Thin) (atgt : (playbill A).job.param.Away X.param A.tgt)
    (z : (rise Z).Grip)
    (h : A.Equivariant B f) (a : X.param.Away Y.param f)
    {g} (e : g ≫ Z.map = f) :
    A.Equivariant Z.act g := by
  subst f
  have w {D} (x : X.space D) : Z.input.app (g.app x) = q.app x :=
    (Z.equivariant.inputs _).symm.trans (h.inputs x)
  let p : A.gd.arr ⟶ Z.gd.arr := {
    app := fun x => ⟨g.app x.src,Actor.lower h.le x.actor,by rw [w]; exact x.fits.lower _⟩
    naturality := fun _ _ => Reframe.Arrow.ext (g.naturality ..) (Actor.lower_map ..) }
  have s : A.tgt ≫ g = p ≫ Z.act.tgt := by
    refine z.unique xs (atgt.comp a) rfl ?_
    ext _ u : 2
    exact (Z.equivariant.act _ _ (p.app u).fits).trans (h.action _ _ u.fits).symm
  exact ⟨h.le,w,fun b x k => congrArg (·.app ⟨x,b,k⟩) s⟩

lemma Theater.eqvt [ChartedAPI R.k]
    (t : Theater A) (z : (rise Z).Noble)
    (h : A.Equivariant B f) (a : X.param.Away Y.param f)
    {g} (e : g ≫ Z.map = f) :
    A.Equivariant Z.act g := by
  have c : (playbill A).job.Clean := t.lofty t.toClean q
  refine eqvt_lift ⟨c.charted.reduced, c.dense⟩ ?_ z.grip h a e
  apply Job.away_of_t
  ext; exact t.t_act ..

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
