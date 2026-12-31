module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowBasic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Tray distances into a rank test, by integrating image length. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowProof

open EN
open scoped Ac
set_option autoImplicit false

variable [Env] {G : Geo finiteKit} [Control G] [Split G]

section

open MeasureTheory (volume)
open intervalIntegral Set

variable (d : DistanceLaw G)
  {T U V W X Y : Type} [Finite T] [AddCommGroup T] [Finite U] [AddCommGroup U]
  [Finite V] [AddCommGroup V] [Finite W] [AddCommGroup W]
  [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]
  {f : Mor (G.socket.cell T) (G.socket.cell U)} {g : Mor (G.socket.cell V) (G.socket.cell W)}
  {k : Mor (G.socket.cell X) (G.socket.cell Y)}
  {η : ℝ} (he : 0 < η)

include d he

lemma area_mono (h : ∀ t ∈ Icc 0 η, mass f t ≤ mass g t) :
    area f η ≤ area g η :=
  mul_le_mul_of_nonneg_left
    (integral_mono_on he.le (d.integrable _ he) (d.integrable _ he) h)
    (by norm_num)

lemma area_add (h : ∀ t ∈ Icc 0 η, mass f t = mass g t + mass k t) :
    area f η = area g η + area k η := by
  unfold area
  rw [← mul_add, ← integral_add (d.integrable _ he) (d.integrable _ he)]
  rw [integral_congr (show EqOn (mass f) (fun t ↦ mass g t + mass k t) (uIcc 0 η) from
    fun t ht ↦ h t ((uIcc_of_le he.le).le ht))]

omit d in
lemma area_linear {a : ℝ} (h : LinearMass f η a) :
    area f η = η ^ 2 * a := by
  unfold area
  have c : EqOn (mass f) (fun t ↦ t * a) (uIcc 0 η) := by
    rw [uIcc_of_le he.le]; exact fun t ht ↦ h t ht
  rw [integral_congr c, integral_mul_const, integral_id]
  ring

lemma area_lower {a δ : ℝ} (h : ∀ t ∈ Icc 0 η, (t - δ*η)*a ≤ mass f t) :
    η ^ 2 * a * (1 - 2*δ) ≤ area f η := by
  have i : IntervalIntegrable (fun t ↦ (t - δ*η)*a) volume 0 η :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (integral_mono_on he.le i (d.integrable _ he) h) (by norm_num : (0 : ℝ) ≤ 2))
  apply le_of_eq
  rw [integral_mul_const, integral_sub (continuous_id'.intervalIntegrable _ _)
    intervalIntegrable_const, integral_const, integral_id, smul_eq_mul]
  ring

end

open Matrix

variable {R T : Type} [Finite T] [AddCommGroup T]
  (v : R → Mor (G.socket.cell T) (G.socket.cell T)) (η ρ : ℝ)

/-- Normalized squared distances. ρ = rate of T. -/
def trayRuler : Ruler R where
  d F H := dist (beam (tray v F) η) (beam (tray v H) η) ^ 2 / (η ^ 2 * ρ)

variable {v η ρ} [CommRing R]
  (d : DistanceLaw G)
  (L : ∀ h ∈ Set.Icc 0 η, TrayLaw v h)
  (he : 0 < η)
  (hr : 0 < ρ) (eq : EN.rate G (.ofFinite T) = ρ)

include L eq

lemma linearMass_tray {m k : Type} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    {F : Matrix m k R} (hF : Full F) :
    LinearMass (tray v F) η (Fintype.card m * ρ) := by
  intro h hh
  rw [(L h hh).full F hF, eq, max_eq_right hh.1]

include d he

theorem tray_norm {m k : Type} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    {F : Matrix m k R} (hF : Full F) :
    dist (beam (tray v F) η) 0 ^ 2 = η ^ 2 * (Fintype.card m * ρ) :=
  d.norm he (linearMass_tray L eq hF)

include hr

theorem tray_valid {δ : ℝ} {x : R}
    (hx : ∀ h ∈ Set.Icc 0 η, (h - δ*η)*ρ ≤ mass (v x) h) :
    (trayRuler v η ρ).Valid x (2*δ) := by
  have pos := mul_pos (sq_pos_of_pos he) hr
  let rank : RankTest R := {
    rk F := area (tray v F) η / (η ^ 2 * ρ)
    one := by
      intros
      rw [div_eq_iff pos.ne', area_linear he (linearMass_tray L eq ⟨1, mul_one _⟩)]
      ring
    mono F H :=
      ⟨div_le_div_of_nonneg_right
          (area_mono d he fun h hh ↦ ((L h hh).product F H).1) pos.le,
        div_le_div_of_nonneg_right
          (area_mono d he fun h hh ↦ ((L h hh).product F H).2) pos.le⟩
    blocks F H := by rw [← add_div, area_add d he (fun h hh ↦ (L h hh).block F H)]
  }
  refine ⟨rank, (le_div_iff₀ pos).mpr ?_, ?_⟩
  · rw [mul_comm]
    apply area_lower d he
    intro h hh
    rw [(L h hh).single]
    exact hx h hh
  · intro m _ _ n _ _ k _ _ F H hF hH
    simp only [trayRuler, rank]
    rw [d.square (tray v (fromRows F H)) he (linearMass_tray L eq hF)
      (linearMass_tray L eq hH) (fun h hh ↦ (L h hh).stack F H)]
    field_simp
    ring

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowProof
