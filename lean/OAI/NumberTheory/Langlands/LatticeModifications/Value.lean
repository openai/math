module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rune

import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Reading full differential measurements

The equipped till cost estimate at translated prices, including
extra derivatives.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Collapse Lab MvPolynomial
open scoped NNRat
open CategoryTheory

def runeAt {ι : Type} [Finite ι] (x : ι → ℂ) (l : List (ι → ℝ)) :
    MvPolynomial ι ℂ →ₗ[ℂ] ℂ :=
  (aeval x).toLinearMap ∘ₗ Euler.diff (rune l)

lemma runeAt_nil {ι : Type} [Finite ι] (x : ι → ℂ) (p) :
    runeAt x [] p = eval x p := by
  simp [runeAt, rune]

namespace Till

variable {σ : Type} {L : Lab σ} {d : Direction L} [Module ℚ≥0 d.desk.E]
    {T : Till d} {dim : ℕ} [TillLaw] [RateTheorem]

theorem Equipped.value_le (h : T.Equipped dim)
    {x z : d.desk.ι → ℂ} {m} (hz : z ∈ d.cone.ctube) (hm : 0 ≤ m)
    (hx : d.cone.FitsC (x + z) (m • im z))
    {s t r} (hc : d.Cheap s t r (im z))
    (l : List (d.desk.ι → ℝ)) (hl : ∀ y ∈ l, d.cone.Fits (r • y) (im z))
    (X : T.home.C.Obj) :
    ‖runeAt x l (T.register.read s X)‖ ≤
      rate dim (t.j+l.length) t.c t.dep m / r ^ (t.j+l.length) * (T.home.P.fare z X).m := by
  obtain ⟨_, _, b, f, p⟩ := hc.budget
  have g := (TillLaw.valid h).register
  have slide : Slide h.law.action T.home.P d.desk.v :=
    ⟨fun hz e => (h.moves e).display h.bench hz,h.v_smul⟩
  have w := (g.laws.canBound hc.sound (g.reads hc.sound) b (by simp)).after_rune l
    (F' := {y | d.cone.Fits (r • y) (im z)}) (fun y e => f y e) hl
  rw [runeAt,LinearMap.comp_apply, AlgHom.toLinearMap_apply, aeval_eq_eval]
  refine (rate_good ..).bound h.bench slide ?_ ?_ w hz hm hc.pos (fun _ e => e) p hx (h.top X)
  · intro z _ q
    apply Price.Strict.sends
    constructor
    · intro _ Y hY
      rw [sub_zero]
      exact (T.home.P.price z).high_iso hY (h.flat q Y).some
    · intro _ Y hY
      rw [add_zero]
      exact (T.home.P.price z).low_iso hY (h.flat q Y).some
  · intro _ _ _ a b c e
    exact (congrArg (Euler.diff (rune l)) ((g.reads hc.sound).add a b c e)).trans (map_add ..)

end Till
end OAI.NumberTheory.Langlands.LatticeModifications
