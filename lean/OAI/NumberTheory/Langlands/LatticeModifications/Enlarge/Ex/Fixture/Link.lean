module
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Fixture
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.PostalBasic

/-! # Linking to bonus seed expansions -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
open _root_.CategoryTheory DG Lab

open PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]

namespace Fixture

variable (e : Fixture K T)

/-- Lift into the bonus seed presentation (same vertices and shoot). -/
def lift {b : e.u.Extension} (h : b.Accounted) :
    e.G.Map e.u.seed where
  obj := Subtype.val
  map f := (h.enlarge f).choose

theorem lift_shoot {b : e.u.Extension} (h : b.Accounted) {i j} (f : e.G.edge i j) :
    ((e.lift h).map f).shoot = f.shoot :=
  (h.enlarge f).choose_spec

def Linked : Prop :=
  ∀ {b : e.u.Extension} (h : b.Accounted) (z : e.u.Sibling e.c b),
    z.seeds.pre (e.lift h) = e.X

/--
Import retention of the bonus seed diagram to get retention for Ex.
Here the studio map `k` includes bonus seeds into a possibly bigger graph.
-/
theorem Linked.posted {e : Fixture K T} (link : e.Linked)
    {b : e.u.Extension} (h : b.Accounted) (z : e.u.Sibling e.c b)
    {U : Studio e.u.F} (k : e.u.seed.Map U.seed)
    {g : U.seed.Rep e.D.C.Obj} (i : g.pre k ≅ z.seeds)
    {s : Stamp U} (p : Posted s e.u.F.cone e.c e.D g) :
    Retains p.mail e.X ((s.labels e.u.F.cone e.c).pre ((e.lift h).comp k)) := by
  rw [← link h z]
  exact ⟨p.shows,⟨Graph.Rep.isoPre
    (Graph.Rep.isoPost i.symm p.send.h ≪≫ Graph.Rep.isoPre p.gen.some k) _⟩⟩

end Fixture
end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
