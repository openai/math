module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.MomentBound
public import OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.Attainment
import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Rounding

/-!
# Amplified certificate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval NNReal Alphabet

namespace MatrixAction

open DigitPhase

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]

structure Halo (s : Bool) (n : ℕ) (B : ℝ) : Prop where
  lit : T.Lit s B (T.extremalLow s n)
  amp (hn : slots (Real.log k) ≤ n)
      (ht : 2/2^n ≤ Real.exp (-4*k))
      {J : Type} [Fintype J] (g : Matrix J J ℂ)
      (hg : ∀ j, ∑ i, ‖g j i‖ ^ 2 ≤ 1) :
    let x : A (ComplexDigits n J) := packPi fun _ => T.extremalLow s n
    displacement (ComplexDigits.round g) x x ^ 2 ≤ Fintype.card J * ampError B k

theorem halo [StateSpace.Facts] (h : PhaseTest.PhaseAttainment) (C : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {A k} (T : MatrixAction A k C) s n, T.Halo s n B := by
  by_cases hc : 1 ≤ C
  swap
  · exact ⟨1,le_rfl,fun T => (hc T.one_le_C).elim⟩
  obtain ⟨K,h₁,h⟩ := h C hc
  let B := max (K+1) (4+K+carryPrice 6+1)
  have hkb : K ≤ B := (le_add_of_nonneg_right zero_le_one).trans (le_max_left ..)
  refine ⟨B,h₁.trans hkb,?_⟩
  intro A k T s n
  obtain ⟨x,hx,hd,hl,hp,ha⟩ := h T (color s (n := n))
    (fun y => (color_le ..).trans (by norm_num))
  have ht : T.Lit s B (T.extremalLow s n) :=
    T.extremalLow_lit s hx hp hl (le_max_left ..) (le_max_right ..)
  refine ⟨ht,?_⟩
  intro hn h₂ J _ g hg
  refine ht.amp hn hx (hp.trans hkb) (hd.trans (add_le_add le_rfl hkb)) _ fun j => ?_
  choose d hmem herr using fun y : ComplexDigits n J => color_round s g y j
  refine (ha (fun i => twist s (g j i)) (by simpa [norm_twist] using hg j) _
    (fun _ => (color_le ..).trans (by norm_num)) d (fun y z h => ?_)
    (fun y => (herr y).trans h₂)).trans hkb
  exact le_trans (by norm_num) (gaussian_separated (hmem y) (hmem z) h)

end MatrixAction

theorem DigitPhase.DecodingBounds.of_estimates [StateSpace.Facts] (h : PhaseTest.PhaseAttainment) : DigitPhase.DecodingBounds where
  lit C := by
    obtain ⟨B,hb,h⟩ := MatrixAction.halo h C
    exact ⟨B,hb,fun T s n => (h T s n).lit⟩

end OAI.NumberTheory.Transcendence.Schanuel
