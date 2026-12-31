module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Concert

/-!
# Partition by mass
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
  {n d : ℕ} {X Y Z : Space k} {G : GD X} {H : GD Z} {s : GhostSystem p G n}
  {L M N : s.Lat} {f : Y ⟶ X}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  [PerfectRing k p]

namespace Standard

variable [PerfectLocal p X]

private lemma window (std : Standard L) (b : Bond L M) :
    ∃ a, Window a M.classify := by
  obtain ⟨a,h⟩ := b.near
  refine ⟨a,?_,?_⟩
  · intro A _ x
    rw [M.classify_app, lat.lattice_pt, ← std x]
    exact b.le x
  · intro A _ x
    rw [M.classify_app, lat.lattice_pt, ← std x]
    exact (h x).1

private lemma ticket (std : Standard L) (b : Bond L M) (w : SpanGap L M d) :
    ∃ j : X ⟶ Tube p k n d, Ticket M j := by
  obtain ⟨_,h⟩ := window std b
  have wt : Weight d M.classify := by
    intro K _ _ _ _ x
    have e := w K x
    rw [std x, Lat.mass_std] at e
    rw [M.classify_app, lat.lattice_pt]; omega
  obtain ⟨j,hj⟩ := tube_lift (h.tight wt)
  exact ⟨j, fun _ _ x => by
    rw [tipped, ← comp_app, hj, M.classify_app, lat.lattice_pt]⟩

variable [PerfectLocal p G.arr] [IsAlgClosed k] [ChartedAPI k]
  [AmpleAPI] [Grass.API] [DropAPI p k] [ProperDescent k]

lemma team (std : Standard L) (b : Bond L M) : Team L M := by
  obtain ⟨a,h⟩ := window std b
  obtain ⟨f,hf⟩ := h.lift
  let bend : ℤ → Fin (a*n+1) := fun z => ⟨min z.toNat (a*n), by omega⟩
  let v := bend ∘ Crate.gap p k n a ∘ ptMap f
  have hl : IsLocallyConstant v :=
    ((Crate.constant p k n a).comp_continuous (continuous_ptMap f)).comp bend
  have cast (t : X.Pt) : ((v t).val:ℤ) = Crate.gap p k n a (ptMap f t) := by
    obtain ⟨i,hi⟩ := Crate.bound (ptMap f t)
    dsimp [v,bend]
    omega
  have dot (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
      (x : X (CommAlgCat.of k K)) :
      (L.atPt x).mass - (M.atPt x).mass = (v (point x ⊥)).val := by
    rw [cast, ptMap_point, Crate.gap_dot, ← comp_app, hf, M.classify_app,
      lat.lattice_pt, std x, Lat.mass_std, zero_sub]
  refine patch_team v hl ?_ ?_
  · intro t
    obtain ⟨K,_,_,_,_,g,rfl⟩ := pointPerfect p t
    rw [ptMap_point, ptMap_point]
    have e := dot K (G.src.app g)
    have e' := dot K (G.tgt.app g)
    rw [← L.act, ← M.act, Lat.mass_gauge, Lat.mass_gauge] at e'
    apply Fin.ext; omega
  · intro i Y H _ _ g u hu
    have std' : Standard (L.pull u) := fun _ _ y => std (g.app y)
    have gap : SpanGap (L.pull u) (M.pull u) i.val := by
      intro K _ _ _ _ y
      exact (dot K (g.app y)).trans (by rw [← ptMap_point, hu])
    obtain ⟨_,tk⟩ := ticket std' (b.pull u) gap
    exact tk.team std' gap

end Standard

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
