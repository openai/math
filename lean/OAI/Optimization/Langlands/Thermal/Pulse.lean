module

public import OAI.Optimization.Langlands.Thermal.Bend

/-!
# Response degree

Represent it by maximizing limiting gain over all sequences representing a
cut. Since the response rate already descends, the maximization is simply
that defining negative charge. Saturation gives semicontinuity.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

variable {C : Climate}

theorem esc_add {u v : ℕ → ℝ} {a : ℝ} {b : EReal} (hu : Tendsto u sky (𝓝 a))
    (hv : Tendsto (fun n => (v n : EReal)) sky (𝓝 b)) :
    Tendsto (fun n => ((u n + v n : ℝ) : EReal)) sky (𝓝 (↑a + b)) := by
  simp only [EReal.coe_add]
  exact (EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))).tendsto.comp
    ((EReal.tendsto_coe.mpr hu).prodMk_nhds hv)

def Climate.τ (C : Climate) := C.r * C.θ

theorem Climate.τpos (C : Climate) : 0 < C.τ := mul_pos C.rpos C.θpos

namespace Fresh

open NumberTheory.Langlands

variable {P : Probe.{u} C} {A B : Weather.{u} C} (H : Fresh P A B)

section

variable (c : ℝ) (G : Legs C P.L)

def sail (n) := (A.F n).tensor (H.e n) (G.scale (air c n))

def gain (n) (x : B.L n) : ℝ :=
  C.τ / air c n * (- (H.sail c G n).gap x)

def rise (n) (x : B.L n) : ℝ :=
  C.θ * H.rate c none (G.X none) n x +
    C.r * 𝔼 i, H.rate c (some i) (G.X (some i)) n x

def lift (x : B.Cut) : ℝ :=
  C.θ * H.wind c none (G.X none) x + C.r * 𝔼 i, H.wind c (some i) (G.X (some i)) x

end

variable {c : ℝ} (hc : 0 < c) (G : Legs C P.L)
include hc

theorem μ_change (n l x) :
    (H.sail c G n).μ l x = (B.F n).μ l x +
      (C.a l * air c n) * H.rate c l (G.X l) n x := by
  rw [rate, mul_div_cancel₀ _ (mul_ne_zero (C.a_ne _) (air_pos hc n).ne'),
    add_sub_cancel]
  rfl

theorem lim_sail (l x) :
    Tendsto (fun n => (H.sail c G n).μ l (x n)) sky (𝓝 (B.massLim l x)) := by
  simp_rw [μ_change _ hc]
  simpa using (B.lim_mass l x).add
    (((lim_air c).const_mul (C.a l)).mul (H.lim_rate hc _ (G.bounded _) x))

theorem lim_out (x) :
    Tendsto (fun n => (H.sail c G n).out (x n)) sky
      (𝓝 (𝔼 i, B.massLim (some i) x)) :=
  tendsto_av fun _ => H.lim_sail hc _ _ _

set_option backward.isDefEq.respectTransparency.types false in
theorem gain_eq (n x) :
    H.gain c G n x = H.rise c G n x + C.τ / c * B.tax n x := by
  rw [gain, rise, Weather.tax]
  simp only [Legs.gap, Legs.out, H.μ_change hc, Climate.a_none, Climate.a_some,
    Finset.expect_add_distrib, ← Finset.mul_expect]
  have := C.θpos
  have := C.rpos
  have := δpos n
  unfold Climate.τ air
  field_simp
  ring

theorem lim_rise (x : B.Rep) :
    Tendsto (fun n => H.rise c G n (x.val n)) sky (𝓝 (H.lift c G (B.cls x))) :=
  ((H.lim_rate_rep hc none (G.bounded _) x).const_mul _).add
    ((tendsto_av fun i => H.lim_rate_rep hc (some i) (G.bounded _) x).const_mul _)

theorem taste_gain (x) :
    B.taste (H.gain c G) x =
      ↑(H.lift c G (B.cls x)) + ↑(C.τ / c) * B.taste B.tax x := by
  refine tendsto_nhds_unique (B.lim_taste ..) ?_
  simp_rw [H.gain_eq hc]
  refine esc_add (H.lim_rise hc G x) ?_
  simp only [EReal.coe_mul]
  exact EReal.Tendsto.const_mul (B.lim_taste ..)
    (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))

theorem bounded_gain (x) : B.taste (H.gain c G) x ≠ ⊤ := by
  rw [H.taste_gain hc]
  exact ((add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (EReal.coe_nonneg.mpr (div_pos C.τpos hc).le) (B.tax_nonpos x))).trans_lt (EReal.coe_lt_top _)).ne

theorem savor_gain (x) :
    B.savor (H.gain c G) x = ↑(H.lift c G x) - ↑(C.τ / c) * B.charge x := by
  rw [sub_eq_add_neg, Weather.charge, mul_neg, neg_neg]
  apply le_antisymm
  · obtain ⟨y, rfl, e⟩ := B.attain (H.gain c G) x
    rw [← e, H.taste_gain hc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (B.taste_le ..)
      (EReal.coe_nonneg.mpr (div_pos C.τpos hc).le))
  · obtain ⟨y, rfl, e⟩ := B.attain B.tax x
    rw [← e, ← H.taste_gain hc]
    exact B.taste_le ..

theorem savor_top : B.savor (H.gain c G) ⊤ = ↑(H.lift c G ⊤) := by
  have h := H.free ⊤
  rw [TopHomClass.map_top] at h
  rw [H.savor_gain hc, h, mul_zero, sub_zero]

theorem savor_bot : B.savor (H.gain c G) ⊥ = 0 := by
  have h := H.free ⊥
  rw [BotHomClass.map_bot] at h
  have z (l) := H.wind_bot hc l (G.bounded l)
  rw [H.savor_gain hc, h, mul_zero, sub_zero]
  simp [lift, z]

def degree {c : ℝ} (hc : 0 < c) (G : Legs C P.L) : Degree B.Cut where
  toFun := B.savor (H.gain c G)
  bot := H.savor_bot hc G
  top_ne_bot := by rw [H.savor_top hc]; exact EReal.coe_ne_bot _
  bounded := B.savor_bounded _ (H.bounded_gain hc G)
  supermod := B.savor_super _ (H.bounded_gain hc G) (fun n x y => by
    simp only [gain, ← mul_add, ← neg_add]
    exact mul_le_mul_of_nonneg_left (neg_le_neg ((H.sail c G n).gap_sub x y))
      (div_pos C.τpos (air_pos hc n)).le)
  usc := B.usc _

omit hc

def pulse : Pulse P B.lens where
  e := H.right
  unit := rfl
  product l y := (H.right_ν l y).trans (congrArg (· * rk y) (H.total l).symm)
  h := B.charge
  nonneg := B.charge_nonneg
  free := H.free
  p := H.wind
  inc h l _ _ t u := H.wind_inc h l t u
  const h := H.wind_constant h
  rect h l _ t := H.wind_right h l t
  concave l _ _ t u _ _ ha hb e x := H.concave ha hb e zero_lt_one l t u x
  rescale h l _ t := H.wind_scale h l t
  D c G := if hc : 0 < c then H.degree hc G else H.degree zero_lt_one G
  formula h G x := by
    erw [dite_eq_left h]
    exact H.savor_gain h G x

include hc

theorem pulse_D : H.pulse.D c G = H.degree hc G := dite_eq_left hc

theorem probe_lift : H.lift c P.legs ⊤ = 0 := by
  have z (l) : H.wind c l (P.legs.X l) ⊤ = 0 := by
    change H.wind c l (P.G l) ⊤ = 0
    rw [H.wind_top hc _ (P.bounded _), P.centered, mul_zero]
  simp [lift, z]

end Fresh
end OAI.Optimization.Langlands.Thermal
