module

public import OAI.NumberTheory.Langlands.LatticeModifications.Xylight.Recognition
public import OAI.NumberTheory.Langlands.LatticeModifications.Bright.Compass
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.LatticeModifications.Xylight.Ray

/-!
# Compass-price recognition on every ruler
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Xylight

open Lab DG Probe Bright

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {ι σ : Type} [Fintype σ] {S : Test ι} {M : Metal} {b : ℕ}
  {s : Stencil σ ι} {d : σ → ℕ}

structure Beam (s : Stencil σ ι) (d : σ → ℕ) (c : Compass S M b) : Prop where
  forward {x y} : (∀ i, x i < y i) →
    S.cone.Pos (qr (s.label y) - qr (s.label x))
  shine :
    ∃ V, Shines S d (fun x => s.label (fun j => (x j).val)) M V ∧
      ∀ z ∈ upper, (S.venue M.price c.priced.feasible).P.price (s.route z) = V z

lemma pos (r : Ruler S s d) {w : σ → ℚ} (h : ∀ i, 0 < w i) :
    S.cone.Pos (qr (s.mat w)) := by
  have vz : (orthant σ).Pos (qr w) := fun i => Rat.cast_pos.mpr (h i)
  have v : ic (qr w) ∈ (orthant σ).tube := by simpa only [mem_tube,im_ic]
  simpa only [mem_tube,Stencil.im_route,im_ic,rx_qr] using r.valid v

lemma beaming [RoofLaw] (rd : Probe.Dyadic.Radiance d)
    (c : Compass S M b) (r : Ruler S s d) :
    Beam s d c where
  forward {x y} h := by
    have hh := pos r (w := y - x) (fun i => sub_pos.mpr (h i))
    simpa [Stencil.label] using hh
  shine := by
    obtain ⟨p⟩ := r.pencil
    have lines : Bright.Lines S s (packet p) :=
      fun _ => ⟨p.rank _,p.label _⟩
    obtain ⟨V,h,e⟩ := (c.tells r).model lines
    have gen : Pencil.Generates p.probe := by
      intro H hk g
      apply ray_gen c.tester s.origin (s.mat 1) (pos r (fun _ => zero_lt_one)) hk
      intro t _
      refine ⟨packet p (t • 1), ?_, ?_, ?_⟩
      · rw [packet,p.rank]; exact zero_lt_one
      · rw [packet,p.label,Stencil.label,map_smul]
      · rw [packet, ← p.probe_ob]
        exact g _
    exact ⟨V,shines_of_pencil p rd c.tester.toGood c.metal.complete
      gen h.toView (fun _ => rfl),e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Xylight
