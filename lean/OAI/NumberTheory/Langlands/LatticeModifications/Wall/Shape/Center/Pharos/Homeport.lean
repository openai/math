module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pharos.Portolan
import OAI.NumberTheory.Langlands.AG.PerfectCart
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar

/-! # Both stage squares -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

open GD Pennon

variable {T : Trait S} {n : ℕ+} {l : ℕ}
    {M : Model (Layer.plain S l) T} {B : Cloak M n}
    {ι : Type} [Finite ι] {A : R.Alg}

namespace Pharos
variable {c : S.Center} {h : S.Fits 1 l} {I : B.Hinge}
    (g : c.Pharos h I ι)

variable [Grass.API] (w : c.Breeze)

omit [Grass.API] in
include g in
lemma haven_pb (t : Pilot I) :
    ∃ j, IsPullback j I.c (c.a.tileChain ..) (coords c h) := by
  have := t.c.left
  have := t.c.right
  obtain ⟨j,e⟩ := (c.a.centered_glass ..).lift (I.c ≫ coords c h) (by
    intro _ _ _ _ _ x
    exact (g.hits _).mpr (g.z.zero _ x))
  refine ⟨j, perfect_cartesian R.p e ?_⟩
  intro A _ z x he
  obtain ⟨y,hy,u⟩ := g.z.center A x ((g.hits _).mp (he ▸ z.2))
  refine ⟨y,⟨Subtype.ext ?_,hy⟩,fun l p => u l p.2⟩
  exact (congrArg (·.app y) e).trans ((congrArg _ hy).trans he.symm)


lemma test_pb (t : Pilot I) {u} (e : u ≫ c.a.tileChain R.p R.k = I.c ≫ coords c h)
    (j) (base : j ≫ c.a.lofty R.p R.k = I.p ≫ u)
    (k : j ≫ c.a.starboard R.p R.k = g.kite w) :
    IsPullback j I.p (c.a.lofty ..) u := by
  have := t.c.left
  have := t.c.right
  have := t.q.left
  have := t.q.right
  have := Pennon.zariski (c.a.stars_rank R.p R.k).isBundle
  have := c.a.starlight_local R.p R.k
  refine perfect_cartesian R.p base ?_
  intro A _ z x hz
  have hh := (g.hits _).mpr (g.z.zero _ x)
  have h0 : u.app x = haven _ hh := Subtype.ext (congrArg (·.app x) e)
  exact g.chart w x hh j (fun {y} hy => (congrArg (·.app y) base).trans
    ((congrArg _ hy).trans h0)) k z (hz.trans h0)

lemma full (t : Pilot I) : Nonempty ((g.manifest w t).Full I) := by
  obtain ⟨j,sq⟩ := g.haven_pb t
  obtain ⟨x,pb,rfl⟩ := map_pb (a := S.bridge h ≫ S.leave 1) sq c.blossom_pb rfl
  exact ⟨g.z.base,x,pb,g.test_pb w t sq.w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pharos


