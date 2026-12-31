module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Grain
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer

/-!
# Width witnesses for padding
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Filter Supply PIT
open scoped Ac Topology

variable {I : Type} {l : Hardware I} {s : Station I} {M : Machine I}


def pin (l : Hardware I) (x : ℚ) : Col → ℚ := fun c => if c = l.col then x else 0

theorem pin_at (x : ℚ) : pin l x l.col = x := ite_eq_left rfl

theorem pin_support (face : s.F = {l.col}) (x : ℚ) : s.F.supports (pin l x) :=
  fun _ hn => ite_eq_right fun e => hn (by simpa [face] using e)

theorem Bare.pin_allowed (b : Bare s l) {A} (u : Allowed s.U s.K s.F A) :
    ∀ᶠ i in s.U.f, (A i).width = pin l ((A i).width l.col) := by
  filter_upwards [b.support u] with i h
  funext c
  by_cases g : c = l.col
  · subst c
    rw [pin_at]
  · rw [pin,ite_eq_right g]
    exact h _ (by simpa [b.face])

theorem Bare.vanish (b : Bare s l) {D} (u : Allowed s.U s.K s.F D)
    (p : ∀ᶠ i in s.U.f, 0 ≤ (D i).width)
    (t : Tendsto (fun i => ((D i).width l.col : ℝ)) s.U.f (𝓝 0)) :
    HasWidth s.U s.F D 0 := by
  refine ⟨Face.supports_zero _, b.support u, p, tendsto_pi_nhds.mpr fun c => ?_⟩
  by_cases g : c = l.col
  · subst c
    apply Rat.isEmbedding_coe_real.tendsto_nhds_iff.mpr
    simpa [Function.comp_def] using t
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [b.support u] with i h
    exact (h _ (by simpa [b.face])).symm

theorem Bare.raised (b : Bare s l) {D} (u : Allowed s.U s.K s.F D)
    {y : Turn s l} (h : Raised y D) :
    ∃ q, y.width ≤ (q : ℚ) ∧ s.F.supports (pin l q) ∧
      ∀ᶠ i in s.U.f, (D i).width + (y.Y i).width = pin l q := by
  obtain ⟨q,u₁,u₂⟩ := h
  refine ⟨q,u₁,pin_support b.face _, ?_⟩
  filter_upwards [u₂,b.support u,b.support y.usage.toAllowed] with i w f g
  funext c
  rw [Pi.add_apply,pin]
  split
  next e => subst c; exact w
  next e =>
    have h : c ∉ s.F := by simpa [b.face] using e
    rw [f c h,g c h,add_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
