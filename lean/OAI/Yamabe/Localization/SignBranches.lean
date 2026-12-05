module

public import OAI.Yamabe.Manifolds.Bundle.VectorBundle
import OAI.Yamabe.Manifolds.Space.Local

namespace OAI

/-!
# Comparing two local lifts
-/

set_option autoImplicit false

public section

namespace Yamabe.Localization.Sign

open Manifolds Filter
open scoped Topology

/-- Two local lifts to a sign pair agree or are opposite as germs. -/
lemma branches {X E : Type} [TopologicalSpace X] [Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : VectorBundle X E} {x : X} {f g : X → E} {l : Filter X} (hl : l ≤ 𝓝 x)
    (hf : P.SmoothSectionAt ⊤ f x) (hg : P.SmoothSectionAt ⊤ g x) (h0 : g x ≠ -g x)
    (h : ∀ᶠ y in l, f y = g y ∨ f y = -g y) :
    (∀ᶠ y in l, f y = g y) ∨ (∀ᶠ y in l, f y = -g y) := by
  let e := fun y => (P.frame x y).symm
  have hf' : ContinuousAt (fun y => e y (f y)) x :=
    SmoothAt.continuousAt (n := ⊤) hf
  have hg' : ContinuousAt (fun y => e y (g y)) x :=
    SmoothAt.continuousAt (n := ⊤) hg
  by_cases hx : f x = g x
  · left
    have hn : e x (f x) ≠ -(e x (g x)) := by
      rw [hx, ← map_neg]
      exact (e x).injective.ne h0
    filter_upwards [h, ((hf'.ne_iff_eventually_ne hg'.neg).mp hn).filter_mono hl] with y hy hy'
    exact hy.resolve_right fun he => hy' (by rw [he, map_neg, Pi.neg_apply])
  · right
    have hn := (e x).injective.ne hx
    filter_upwards [h, ((hf'.ne_iff_eventually_ne hg').mp hn).filter_mono hl] with y hy hy'
    exact hy.resolve_left fun he => hy' (congrArg _ he)

lemma ne_neg_of_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) : v ≠ -v := by
  intro h
  have hz : (2:ℝ) • v = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact h
  exact smul_ne_zero two_ne_zero hv hz

end Yamabe.Localization.Sign

end

end OAI
