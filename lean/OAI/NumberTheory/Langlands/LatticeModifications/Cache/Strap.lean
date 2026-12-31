module
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Tread
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Carries.Porthole
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Journey

/-!
# A few geometric identities for backing
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory DG Emission Supply PIT

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {F G : Face} {m : S.Records}
variable {h : Perch x U F G m}

theorem Stand.tracks : Tracks x U F m := by
  intro v w e p _ _
  rfl

theorem Perch.program_id (h : Perch x U F G m) (p : h.tX.Packet) :
    h.program.arrow p p (MX.id _ _) = 𝟙 _ :=
  h.program.arrow_id _


open Shuttle

omit [Serre.Available] in
lemma catch_id {M : Machine I} {H : Hedge M} {v : Viewer M} (a : Raw H v)
    {e : H.Arrow a.grain a.grain} (he : e.shoot = .id _ _) :
    catchEdge a a e = 𝟙 _ := by
  apply Yard.year_ext
  filter_upwards [yearCatch (a := a) (b := a) e,Yard.year_id a] with i hi hi'
  rw [hi,he,hi']
  exact Bench.Eye.Carries.id (v.lamp i).eye (M.R i) (a.grain.atom i)

lemma Perch.peg (g : Hinged h.hedgeX (x.viewer m))
    (j : Nonempty (h.rawGen.post h.j.h ≅ h.posGen)) (v : h.net.Obj) :
    ∃ e : h.net.edge v v, e.shoot = Shoot.id _ _ ∧
      h.rawGen.map e = 𝟙 _ ∧ h.posGen.map e = 𝟙 _ := by
  have coherent : h.hedgeX.Coherent := by
    unfold Hedge.Coherent
    rw [g.openGuard]
    exact .of_forall fun _ => Guard.coherent_any
  let e : h.net.edge v v := Hedge.Arrow.id coherent _
  have q : h.rawGen.map e = 𝟙 _ := by
    let a := (caught h.hedgeX (x.viewer m)).obj v
    change (cpx.ι _).map (catchEdge a a e) = _
    rw [catch_id a (e := e) rfl, CategoryTheory.Functor.map_id]
    rfl
  refine ⟨e,rfl,q,?_⟩

  obtain ⟨i⟩ := j
  have n := i.hom.naturality e
  let k := (Graph.Rep.isoAt i v).hom
  change h.j.h.map (h.rawGen.map e) ≫ k = k ≫ _ at n
  rw [q,CategoryTheory.Functor.map_id,Category.id_comp] at n
  exact (cancel_epi k).mp (n.symm.trans (Category.comp_id k).symm)


lemma Trolley.root {M : Type} [GeneralizedBooleanAlgebra M] (t : Trolley h M)
    {P : Price h.X.triCat} {Q : Price h.Y.triCat} (w : PipeWorks P h.j Q)
    (pilot : ∀ i, Pipe P h.j Q ((vert _ i).enh.comp t.hull.S.src))
    (j : Nonempty (h.rawGen.post h.j.h ≅ h.posGen))
    {d : Unit → ℕ} {σ} (p : h.tX.Pencil d σ) :
    Nonempty ((t.SPlane p).Root h.posGen) := by
  obtain ⟨F,-,⟨i⟩⟩ := w.pointwise _ pilot
  change Nonempty ((t.hull.S.strip p h.rawGen).Root h.posGen)
  rw [Nick.strip_eq]
  have (x : Probe.Line ℚ d) : ((instrument p h.Y).obj x).Additive :=
    inferInstanceAs (h.tX.atPacket h.Y (p.f.obj x)).h.Additive
  exact ⟨Nick.rootFrom _ _ _ _ _ j.some _ i⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Cache
