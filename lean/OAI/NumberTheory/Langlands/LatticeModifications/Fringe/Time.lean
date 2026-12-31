module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Dial.Chime
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Ribbon.Beam
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Ratchet

/-!
# Contracting the dial
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {n d : ℕ} {X Y : Space k} {A : CommAlgCat.{0} k} [PerfectRing A p]

namespace Dial

variable [ChartedAPI k] [IsAlgClosed k] (D : Dial p k n d)

lemma glue [DropAPI p k] : Glue D.chime := by
  intro Z j hz uj surj eqn
  have := hz.qcSepScheme
  have := noetherian hz
  have := perf p hz
  have dot (t : Z.Pt) : ∃ x : Dot D.base, t ⤳ spot (j.app x) := by
    obtain ⟨y,hy⟩ := dotted hz (isClosed_closure (s := {t})).isLocallyClosed
      (Set.singleton_nonempty t).closure
    obtain ⟨x,rfl⟩ := dot_lift p (dotted D.pqp) (QcSepScheme.sep _) surj y
    exact ⟨x,specializes_iff_mem_closure.mpr hy⟩
  have b : lat.Box d (D.chime ≫ tube p k n d) :=
    box_iff.mpr ⟨Cell.window.comp _, Cell.weight.comp _⟩
  obtain ⟨L,hL,e⟩ := DropAPI.desc j surj uj dot b
    (by rw [← Category.assoc,eqn,Category.assoc])
  obtain ⟨g,rfl⟩ := tube_lift hL
  exact ⟨g,(cancel_mono (tube p k n d)).mp e⟩

lemma model : ImageModel D.chime D.flag.tone := by
  have beam := Ribbon.beam D.starts D.chime (tipped p k n d) tipped_inj (fun x => D.chime_tip x)
  have := noetherian (D.pqp.prod D.pqp)
  have := noetherian D.pqp
  obtain ⟨I,_⟩ := exists_interval k k p
  have := D.pqp.charted.isPerfect p
  exact beam.contract (sharp D.pqp) (fun c => c.perfectRing p)
    (dotted D.pqp).bright
    (solid _ (Cell.sep ..) (reduced_k p)) (D.chime_still I)

end Dial

variable (p k) [ChartedAPI k] [AmpleAPI] [Grass.API]

abbrev star (J : Type) := (shineSpace k J).perfection p

lemma star_props (J : Type) [Finite J] :
    PerfectQP (star p k J) ∧ UniversallyClosed (star p k J).toPt := by
  have h : ProjMap (shineSpace k J).toPt :=
    ⟨proper_projSpace _ _,_,ProjSpace.relAmple_O1 _ _⟩
  have := (PerfectQP.pt (k := k) p).charted.isPerfect p
  exact ⟨h.qp.perfection p, (h.pqpProper p).universallyClosed.comp
    (ClosedImm.of_isIso (perfection.proj p (pt k))).universallyClosed⟩

def Starred (X : Space k) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (i : X ⟶ star p k J), ClosedImm i

variable {p k}

lemma Starred.props [PerfectLocal p X] (h : Starred p k X) :
    PerfectQP X ∧ UniversallyClosed X.toPt := by
  obtain ⟨J,_,_,i,hi⟩ := h
  exact ⟨closed_pqp p (star_props p k J).1 hi, hi.universallyClosed.comp (star_props p k J).2⟩

variable [IsAlgClosed k] [DropAPI p k]

theorem Dial.rings (D : Dial p k n d) : Starred p k (Tube p k n d) ∧
    ∃ (C : Pic (Tube p k n d)),
      Pic.pull D.chime C = ∑ i, (D.flag.tone i).cls := by
  obtain ⟨J,_,_,j,h,e⟩ := D.model
  let g := perfection.homLift p j
  let f := perfection.proj p (shineSpace k J)
  have eq : g ≫ f = j := perfection.homLift_proj ..
  have ker (x y : Dot D.base) : g.app x = g.app y ↔ D.chime.app x = D.chime.app y := by
    rw [← h, ← eq]
    exact ((PerfectEquiv.proj p _ _).1.eq_iff).symm
  obtain ⟨i,hi,ei⟩ := factor p D.pqp D.uc (Cell.sep ..)
    (star_props p k J).1 (star_props p k J).2 D.glue D.chime_surj ker
  refine ⟨⟨J,inferInstance,inferInstance,i,hi⟩, Pic.pull (i ≫ f) (ProjSpace.O1 _ _).cls,?_⟩
  rw [← Pic.pull_comp, ← Category.assoc,ei,eq,e]

variable (p k n d)

theorem tube_star : Starred p k (Tube p k n d) :=
  (Dial.exists_dial p k n d).elim (fun D => D.rings.1)

theorem cell_star (a : ℕ) : Starred p k (Cell p k n a d) := by
  obtain ⟨f,hf⟩ := Cell.emb p k n d a
  obtain ⟨J,fin,ne,i,hi⟩ := tube_star p k n d
  exact ⟨J,fin,ne,f ≫ i,hf.comp hi⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
