module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Approx
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Tube.Projection
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.DiskGap

/-!
# Gap principle for the arithmetic tube

Consider points of a fixed depth, and box constraints on finitely
many approximable functions there. If the box can be enlarged
slightly without changing whether the constraints hold, then the
constraints can be tested just at honest crossings.

Proof: pass to one finite model and use disc connectedness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Tube

variable {p : ℕ} [Fact p.Prime]

private lemma norm_chain_lt {a b : Cp p} {r : ℝ} (h : dist a b < r) (h' : ‖a‖ < r) :
    ‖b‖ < r := by
  rw [← dist_zero_left] at h' ⊢
  exact (dist_triangle_max _ _ _).trans_lt (max_lt h' h)

lemma gap [LocalInput p] {ι : Type} [Finite ι] {c : ℕ}
    (f : ι → Tube p → Cp p) (hf : ∀ i, Approx c (f i))
    {l u : ι → ℝ} (hl : ∀ i, 0 < l i) (hu : ∀ i, l i < u i)
    (y : Tube p) (hy : c ≤ y.h)
    (hgap : ∀ z : Tube p, z.h = y.h →
      (∀ i, ‖f i z‖ < u i) → ∀ i, ‖f i z‖ ≤ l i)
    (hcross : ∀ g, ∀ i, ‖f i (cross y.deep g)‖ ≤ l i) :
    ∀ i, ‖f i y‖ ≤ l i := by
  obtain ⟨m, P, approx⟩ := (Approx.finite_family f hf l hl).exists
  obtain ⟨v, hv⟩ := y.exists_fits m
  obtain ⟨a, ha⟩ := exists_nearest m.nonempty v
  suffices ∀ i, ‖(P i).eval v‖ ≤ l i by
    exact fun i => norm_chain ((dist_comm ..).trans_le (approx _ hy _ hv i)) (this i)
  refine disk_gap P hu (x := a) ?_ ?_ v le_rfl
  · obtain ⟨g, hg, rfl⟩ := (m.mem _).mp ha.1
    intro i
    let τ : inertia p := ⟨g, hg⟩
    exact norm_chain (approx (cross y.deep τ) hy _ (cross_fits y.deep τ m) i) (hcross _ i)
  · intro w hw hbox
    obtain ⟨z, hz, hzw⟩ := lift y.deep ((ha.disc hw).trans hv.deep)
    have app := approx z (hy.trans_eq hz.symm) w hzw
    have hit := hgap z hz fun i =>
      norm_chain_lt ((dist_comm ..).trans_lt ((app i).trans_lt (hu i))) (hbox i)
    exact fun i => norm_chain (app i) (hit i)

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
