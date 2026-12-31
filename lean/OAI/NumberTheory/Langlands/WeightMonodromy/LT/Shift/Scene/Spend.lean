module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Scene.Meter

/-!
# Spread and retention cost of rank walk
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

set_option autoImplicit false

open Real _root_.Filter Topology _root_.NumberField Incidence Incidence.Packets Packets.Smooth

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

namespace Scene

variable (x : Scene E K)

open Horizon

private lemma pair (c : ℝ) :
    day.Up (-x.P.β) (fun T => c * ((x.walk T).bins : ℝ) * (x.walk T).δ) :=
  (((x.bins_rate day).up.const_mul c).mul (x.δ_rate day).up).relax (by linarith)

private lemma loss (b : ℝ) :
    day.Up (-x.P.β) (fun T => RankMotion.loss (sharp x.P.η T) b
      (x.walk T).δ (x.walk T).τ (x.walk T).bins (x.walk T).steps) := by
  have u := ((((x.τ_rate day).up.const_mul 3).add (x.pair 4)).mul_const b).add
    (((x.sharp_rate day).up.const_mul (22 * (b+3)^2)).relax
      (by linarith only [x.P.short,x.P.tiny]))
  have v := ((x.sharp_rate day).up.const_mul (11 * (b+3)^2)).add
    ((((x.δ_rate day).up.const_mul 8).mul_const b).relax
      (by linarith only [x.P.η_pos,x.P.β_pos]))
  exact u.add ((((x.steps_rate day).div (x.bins_rate day)).up.mul v).relax
    (by linarith only [x.P.short,x.P.β_pos]))

private lemma dev : day.Up (-3*x.P.β) (fun T => deviation (x.walk T)) := by
  have h := (x.error_rate day).up
  have m := ((x.M_rate day).mul (x.read_rate day)).up.relax (b := -3*x.P.β)
    (by linarith only [x.P.β_pos])
  exact (m.add h).add h

private lemma variance (c : ℝ) :
    ∀ᶠ T in atTop, ((x.walk T).steps:ℝ) * (c * (x.walk T).read^2) ≤
      (x.walk T).τ * (x.walk T).error^2 :=
  ((x.steps_rate day).up.mul (((x.read_rate day).pow 2).up.const_mul c)).le
    ((x.τ_rate day).mul ((x.error_rate day).pow 2))
    (by push_cast; linarith only [x.P.β_pos])

private lemma room :
    ∀ᶠ T in atTop,
      ((x.walk T).M * (x.walk T).size + (x.walk T).steps * (x.walk T).size) *
      (x.c.C * x.c.base ^ x.a T) ≤ x.c.base ^ x.n T := by
  have m := (x.M_rate day).up.relax (b := 2) (by linarith only [x.P.tiny])
  have s := (x.size_rate day).up
  exact (((m.mul s).add ((x.steps_rate day).up.mul s)).mul
    ((x.low_rate day).up.const_mul x.c.C)).le (x.long_rate day)
    (by linarith only [x.P.tiny])

private lemma drift (c d : ℝ) :
    ∀ᶠ T in atTop,
      c * (deviation (x.walk T) * (d * (x.c.C * x.c.base ^ x.a T))) ≤ 1 :=
  ((x.dev.mul (((x.low_rate day).up.const_mul x.c.C).const_mul d)).const_mul c).le
    (day.pos_rate one_pos) (by linarith only [x.P.β_pos])

theorem budget {ε} (hε : 0 < ε) :
    ∀ᶠ T in atTop, WalkBudget x.c x.R x.staff.L₀ x.P.η T (x.a T) (x.n T) ε (x.walk T) := by
  have h := neg_neg_of_pos x.P.β_pos
  have h1 := (x.τ_rate day).up.lt (day.pos_rate (a := 1/2) (by norm_num)) h
  have h2 := (x.pair 2).le (day.pos_rate one_pos) h
  have h3 := entropy x.rod (x.τ_rate day) (x.M_rate day) (x.δ_rate day)
    (by linarith only [x.P.β_pos]) (by linarith only [x.P.β_pos])
  have h4 := (x.loss x.staff.L₀.d).le (day.pos_rate hε) h
  filter_upwards [h1,h2,h3,h4, x.variance (Fintype.card (Axis E)), x.room,
    x.drift (Fintype.card (Axis E)) (axisFactor E)] with T h1 h2 h3 h4 h5 h6 h7
  exact ⟨exp_pos _, (exp_pos _).le, (le_abs_self _).trans_lt h1, capExp_pos ..,
    h2,h3,h4, exp_pos _, (exp_pos _).le, (exp_pos _).le, h5,h6,h7⟩

end Scene
end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
