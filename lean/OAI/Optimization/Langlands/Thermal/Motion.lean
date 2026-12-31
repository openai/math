module

public import OAI.Optimization.Langlands.Thermal.Window
import OAI.Optimization.Langlands.Thermal.Mix

/-!
# The energy bound and dynamics

The rebate estimate gives
`v₂ / 2 - τ(1/2 + ε) ≤ ∫ (profit + min z 0)`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

variable {C : Climate}

namespace Fresh

open NumberTheory.Langlands

variable {P : Probe.{u} C} {A B : Weather.{u} C} (H : Fresh P A B)

variable {c : ℝ} (hc : 0 < c)
def plume (_ : Fresh P A B) (c : ℝ) (l : C.Leg) (n : ℕ) : ℝ :=
  (A.F n).μ l ⊤ * mist (P.G l) ⊤ (C.a l * air c n)

theorem lim_plume (c l) :
    Tendsto (H.plume c l) sky (𝓝 (B.ν l ⊤ * ((P.G l).d2 0 ^ 2 * (1/2)))) := by
  rw [H.total, ← mist_top]
  have t := (lim_air c).const_mul (C.a l)
  rw [mul_zero] at t
  exact (A.lim_ν l ⊤).mul (((continuous_mist (P.bounded _) _).tendsto _).comp t)

include hc

theorem μ_end (l n) :
    (H.leanLegs c n).μ l ⊤ = (A.F n).μ l ⊤ + (C.a l * air c n)^2 * H.plume c l n := by
  have r := mass_tensor (H.e n) (C.a_ne l) ((A.F n).X l) ((P.G l).scale (air c n)) ⊤ ⊤
  rw [expand_mass (C.a_ne l) (air_pos hc n).le (P.bounded l) ⊤,
    Score.pair_ind_top, P.centered, P.norm, show (H.e n).rect ⊤ ⊤ = ⊤ by simp] at r
  change (H.leanLegs c n).μ l ⊤ = (A.F n).μ l ⊤ * _ at r
  rw [r, plume]
  ring

theorem bill (n) :
    C.τ * ((H.endpoints c n - 1) / air c n ^ 2) =
      C.θ * H.plume c none n + C.r * (𝔼 i, H.plume c (some i) n)
      - (C.τ * C.θ / c^2) * ((A.F n).gap ⊤ / δ n^2) := by
  have u : (A.F n).μ none ⊤ = 1 := (A.bal n).unit
  simp only [endpoints, Legs.gap, Legs.out, H.μ_end hc, Climate.a_none, Climate.a_some,
    u, Finset.expect_add_distrib, ← Finset.mul_expect]
  have := C.θpos
  have := C.rpos
  have := δpos n
  unfold Climate.τ air
  field_simp
  linear_combination C.r * C.θ * C.θr

theorem lim_bill :
    Tendsto (fun n => C.τ * ((H.endpoints c n - 1) / air c n ^ 2))
      sky (𝓝 (B.lens.v₂ P / 2)) := by
  simp_rw [H.bill hc]
  have z : B.ν none ⊤ = 1 := (B.lens.root _).trans B.lens.norm
  have t := ((H.lim_plume c none).const_mul C.θ).add
    ((tendsto_av fun i => H.lim_plume c (some i)).const_mul C.r)
  simp only [z, one_mul, ← mul_assoc, ← Finset.expect_mul] at t
  rw [← add_mul] at t
  have v := t.sub (A.lim_gap_top_sq.const_mul (C.τ*C.θ/c^2))
  rw [mul_zero, sub_zero, mul_one_div] at v
  exact v

theorem lim_fee :
    Tendsto (fun n =>
      (Real.exp ((1/2 + C.ε) * air c n^2 + δ n^3) - 1) / air c n^2)
      sky (𝓝 (1/2 + C.ε)) := by
  have t := (lim_air c).pow 2
  rw [zero_pow (by decide)] at t
  have u := (limδ.div_const (c^2)).const_add (1/2 + C.ε)
  rw [zero_div, add_zero] at u
  refine (lim_exp_sub t (fun n => (pow_pos (air_pos hc n) 2).ne') u).congr fun n => ?_
  have r : air c n^2 * (1/2 + C.ε + δ n / c^2) = (1/2 + C.ε) * air c n^2 + δ n^3 := by
    unfold air; field_simp
  rw [r]

omit hc

theorem good : H.pulse.Good := by
  intro c hc
  have u := H.window hc ((H.lim_bill hc).sub ((lim_fee (C := C) hc).const_mul C.τ))
  have k := u (by
    filter_upwards [(lim_air c).eventually (ge_mem_nhds H.pos)] with n hn
    have e : (H.leanLegs c n).heat ≤ Real.exp ((1/2+C.ε) * air c n^2 + δ n^3) :=
      (H.play n).test _ ⟨(air_pos hc n).le, hn⟩
    rw [← mul_sub, ← sub_div, sub_sub_sub_cancel_right]
    have := C.τpos
    gcongr)
  unfold Climate.τ at k
  linarith

def advance : Advance P A.lens B.lens where
  s := H.pulse
  good := H.good
  left := H.left
  rect := H.rect

end Fresh

theorem dynamicsTheorem : DynamicsTheorem.{u} := by
  intro C P hg
  obtain ⟨η, hη, g⟩ := hg
  let z (n) := (g (δ n^3)
    ⟨pow_pos (δpos _) _, pow_le_one₀ (δpos _).le (δle _)⟩).some
  let s : Set (Weather C) := {A | ∀ n, A.seq n ∈ (z n).states}
  refine ⟨Weather.lens '' s, Set.Nonempty.image _ ?_, ?_, ?_⟩
  · choose a ha using fun n => (z n).live
    exact ⟨⟨a, fun n => (z n).balanced _ (ha n)⟩, ha⟩
  · rintro _ ⟨A, -, rfl⟩
    exact A.mixed
  · rintro _ ⟨A, h, rfl⟩
    choose b hb h' using fun n => (z n).play _ (h n)
    let B : Weather C := ⟨b, fun n => (z n).balanced _ (hb n)⟩
    let H : Fresh P A B := ⟨η, hη, fun n => (h' n).some⟩
    exact ⟨B.lens, ⟨B, hb, rfl⟩, ⟨H.advance⟩⟩

end OAI.Optimization.Langlands.Thermal
