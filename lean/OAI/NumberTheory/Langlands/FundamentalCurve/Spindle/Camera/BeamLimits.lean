module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Beam
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.CameraHeat

/-!
# Limits for centered grades
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

namespace Camera
variable (a : Camera U Λ H)

variable (b : Beam M U w J) (c : Col)

lemma w_cold {A} (h : A ∈ tests J) : Tendsto (fun i => ((a.low b c i).w A).toReal) U.f (𝓝 0) := by
  let P Z := (∀ i, M.PSD (a.aim b Z i)) ∧
    Tendsto (fun i => ((a.roll w c i).tension (a.aim b Z i)).toReal) U.f (𝓝 0)
  suffices f : P (sym A) from f.2.congr fun i => by
    rw [low,(a.lined w c i).low_w _ h,aim,M.focus_sym]
  apply tests_induction h
  · rintro X Y ⟨hx,x⟩ ⟨hy,y⟩
    simp only [P,aim,map_add]
    have t := (x.add y).const_mul 2
    rw [add_zero,mul_zero] at t
    refine ⟨fun i => (hx i).add (hy i), tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds t (fun _ => ENNReal.toReal_nonneg) ?_⟩
    intro i
    have f := (a.thick w c i).safe_V a.stove.pin (hx i)
    have g := (a.thick w c i).safe_V a.stove.pin (hy i)
    have l := (a.lined w c i).tension_add (hx i) (hy i)
    simpa [ENNReal.toReal_add f g] using ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simp [f,g])) l
  · intro j x
    refine ⟨a.aim_pos b (probe_mem _ _), ?_⟩
    fin_cases j
    · simp only [aim,Fin.zero_eta,M.focus_probe]
      exact a.tension b.angle.follows c (b.aim x)
    simp [aim,fun i => (a.lined w c i).tension_zero]

open scoped Matrix.Norms.Elementwise

lemma e_cold [Axial S] [EnergyTheory.{0}] : Tendsto (a.rentL b c) U.f (𝓝 0) := by
  apply SeesSym.zero.tendsto (fun i => (a.low_ax b c i).sym)
  intro j k x y
  rcases (show j = 1 ∨ j = 0 by omega) with rfl | rfl
  · exact tendsto_const_nhds.congr (fun i => ((a.lined ..).rent_one _ x k y).symm)
  rcases (show k = 1 ∨ k = 0 by omega) with rfl | rfl
  · refine tendsto_const_nhds.congr (fun i => ?_)
    rw [(a.rentL b c i).sym]
    exact ((a.lined ..).rent_one _ y _ x).symm
  · exact (a.due b.angle.follows c (b.aim x) (b.aim y)).congr
      fun i => ((a.lined ..).rent_probe _ x y).symm

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
