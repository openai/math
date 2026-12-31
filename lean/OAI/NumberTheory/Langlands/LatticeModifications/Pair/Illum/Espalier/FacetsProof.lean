module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier.Trellis
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Beamlet.Playing
import all OAI.NumberTheory.Langlands.LatticeModifications.Pair.Panel.PlateModel
import all OAI.NumberTheory.Langlands.LatticeModifications.Pair.Plate.PlateFund
import OAI.NumberTheory.Langlands.Price.Distance

/-! # Sharp grids in the pairing engine

Here reusing the implementation of `Plate.plan`: for the scales here
we can set the repetition budget as a function of d and n only.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier

open Probe Panel

variable {d : ℕ}

lemma framed (p : Plate d 0) {w : Unit → ℂ} (g : Geometry d p.top w) :
    Framed p.panel w where
  upper := g.up
  left i h := by unfold drift; linarith [g.left i h]
  right := by
    have := g.right p.panel.headRight (corner _ _)
    unfold drift; linarith

lemma uniform {c : ℝ → ℝ} (pos : ∀ t, 0 < c t) (n : ℕ) :
    ∃ b, ∀ p : Plate d 0, p.top = n → ∀ w, Geometry d p.top w →
      Escrow p.panel b w c n := by
  by_cases h : ∃ p : Plate d 0, p.top = n ∧ ∃ w, Geometry d p.top w
  case neg =>
    exact ⟨⟨0,0,0⟩, fun p top w g => False.elim (h ⟨p,top,w,g⟩)⟩
  obtain ⟨p,rfl,w,g⟩ := h
  obtain ⟨b,_,e⟩ := (framed p g).escrow (cost := fun _ => c p.top) (fun _ => pos _)
  refine ⟨b, fun p' t w' g' => ?_⟩
  have eq : p'.panel = p.panel := by
    cases p; cases p'; cases t; rfl
  refine ⟨framed p' g', ?_, e.positive, e.repeatBox, e.repeats, e.K, ?_, e.depth⟩
  · intro x
    rw [← t]
    exact g'.near _ (x.property ())
  · rw [eq]; exact e.card

lemma funding [MeshAPI] [BoxedAPI] [ComparisonAPI] {K}
    (large : minimum d ≤ K)
    (allowance : (table (one d)).height drift ≤ K) :
    ∃ b : ℕ → Budget, ∀ p : Plate d 0, p.budget = b p.top →
      ∀ z, SharpGrid K 0 p.step p.top z → Plate.Planned p.panel p.zoom (pt z) p.budget := by
  choose b funds using uniform (d := d) ((table (one d)).cost_pos drift)
  refine ⟨b, fun p budget z sharp => ?_⟩
  rw [budget]
  obtain ⟨g,high,up⟩ := trellis large p.zoom sharp
  have esc := funds p.top p rfl _ g
  have ho := ok (p := p.panel) (esc.positive.trans_le esc.K) esc.repeatBox
  refine ⟨ho, ?_⟩
  intro _ C A _ _ E _ _ P H zer Q Q' F disp near r e
  obtain ⟨V,ma,mm⟩ := meshes (one d) P drift (by unfold drift; norm_num) _
    (fun i => allowance.trans (high i))
  have f := disp.trans (Zoom.display P p.zoom _ (fun _ => up))
  rw [Plate.wide_eq] at e
  exact Plate.via near f mm ho e (Panel.model zer esc ma)

public theorem facets [MeshAPI] [BoxedAPI] [ComparisonAPI] (d : ℕ) :
    ∃ K b, Facets d K b := by
  let K := max (minimum d) ((table (one d)).height drift)
  have large : minimum d ≤ K := le_max_left ..
  obtain ⟨b, plan⟩ := funding large (le_max_right ..)
  have nonneg : 0 ≤ drift := by unfold drift; norm_num
  refine ⟨K, b, one_pos.trans_le ((one_le d).trans large), ?_, ?_, ?_, ?_⟩
  · intro x s n z h
    let u : Zoom Unit := ⟨pt s, pt x, fun _ => h.step⟩
    exact (trellis large u h).1.fits
  · intro _ _ _ I U f F m O g a v t r p h P z cost sharp disp
    have e := t.agrees r h disp.exact
    rw [Plate.draw_wide] at e
    exact ⟨v.prints t r h, (plan p cost z sharp).projects g.ready.tails.zeroth
      disp ((Price.Close.refl P).mono nonneg) e⟩
  · intro p h cost sharp
    exact p.ready_of_planned (plan p cost _ sharp)
  · intro _ p z cost sharp D A _ _ E _ _ P H zer Q F disp r e
    rw [Plate.draw_wide] at e
    exact (plan p cost z sharp).projects zer disp ((Price.Close.refl Q).mono nonneg) e

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier
