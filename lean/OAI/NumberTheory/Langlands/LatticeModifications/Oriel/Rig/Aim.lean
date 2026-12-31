module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rig.Ride

/-! # Aiming through a lens -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP Flight
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {c z : Seal.Mode}
  {σ : Type} [Fintype σ] {d : σ → ℕ}

-- DG-deferred lights.
set_option backward.isDefEq.lazyProjDelta false

namespace Rig

variable (r : Rig t U F a m b s c z d)

variable {w w' : (x.scene U F m).seed.Obj} {y y' : ℚ}
  {p : knot t U F a m}
  (f : (x.scene U F m).seed.edge w w')
  (h : Bino w y p) (h' : Bino w' y' p)


abbrev cell := vault U m (r.v.ok h.free)

abbrev line (p : knot t U F a m) :=
  (t.bill U F a m).stampMX
    ((t.bill U F a m).grove.mx _ ((t.entrance U F a m).map f)) p.val

abbrev shot : Mor (r.cell h) (r.cell h') :=
  (step x U).map _ _ ((x.viewer m).map (line f p))

abbrev through := sigil_top r.v r.S p h.free h.zero

abbrev stroke (t : Narrow x) (a : ℚ) (z : Seal.Mode) :=
  ((t.scene U F a m).gen z).map ((t.entrance U F a m).map f)

omit [Serre.Available] in
private lemma via {C D : Type} [SmallCategory C] [SmallCategory D] (G : C ⥤ D)
    {A B E L} {f : A ⟶ B} {g : B ⟶ E} {u : A ⟶ L} {v : L ⟶ E}
    (s : f ≫ g = u ≫ v) {X} (e : X ⟶ G.obj A) :
    (e ≫ G.map f) ≫ G.map g = (e ≫ G.map u) ≫ G.map v := by
  rw [Category.assoc,Category.assoc,← G.map_comp,← G.map_comp,s]

lemma beam :
    (r.viewer p).map (stroke f t a z) ≫ (r.through h').hom =
      (r.through h).hom ≫ r.Y.up.map (r.shot f h h') := by
  have n := r.S.naturality ((t.entrance U F a m).map f) _ h.free.live h'.free.live
  refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _) n).trans ?_)
  exact via r.Y.up
    (r.v.toMonoView.natural_full h.free h'.free (line f p) (r.v.whole h'.free h'.zero)) _

variable {u} (i : r.Lens u p)

abbrev aim :=
  r.portal w i ≪≫ r.glass.mapIso (r.through h)

lemma portal_map :
    (sight r.j u).map (r.obj.map f) ≫ (r.portal w' i).hom =
      (r.portal w i).hom ≫ r.glass.map ((r.viewer p).map (stroke f t a z)) := by
  change _ ≫ ((sight r.j u).map (r.V.hom.app w') ≫ i.hom.app _) =
    ((sight r.j u).map (r.V.hom.app w) ≫ i.hom.app _) ≫ _
  erw [Category.assoc,← Category.assoc, ← Functor.map_comp,r.V.hom.naturality,
    Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (i.hom.naturality (stroke f t a z))

lemma aim_map :
    (sight r.j u).map (r.obj.map f) ≫ (r.aim h' i).hom =
      (r.aim h i).hom ≫ r.glass.map (r.Y.up.map (r.shot f h h')) := by
  exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) (r.portal_map f i)).trans
    (via r.glass (r.beam f h h') _))

variable (hy : 0 ≤ y)
    (ρ : Receipts (x.machine m) (purchase w p).box)

abbrev fee : Sb (r.cell h) := cut t U F a m y (r.v.ok h.free) ρ

lemma aim_edge (v : Receipts.Valid U ρ) :
    Same ((sight r.j u).map (r.edge w hy) ≫ (r.aim h i).hom)
      (r.glass.map (r.Y.up.map (r.fee h ρ).incl)) := by
  refine Same.trans ?_ ((sigil_cut r.v r.S p h.paid h.yaw v).map r.glass)
  refine ⟨i.app _, (Category.assoc ..).symm.trans
    ((congrArg (· ≫ _) (r.align w hy i)).trans ?_)⟩
  erw [Category.assoc]
  exact congrArg (_ ≫ ·) ((r.glass.map_comp _ _).symm.trans
    (congrArg _ (ease_sigil r.v r.S w hy p h.paid h.free h.zero)))

end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
