module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourTune

/-!
# Asymptotics for tuning
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Real Digit Fr
open scoped _root_.Topology
namespace AirPlan

abbrev rises := comap Micro.M atTop

lemma mTop : Tendsto Micro.M rises atTop := tendsto_comap
lemma lgTop : Tendsto Micro.lg rises atTop := tendsto_log_atTop.comp mTop

def Order (d : ℕ) (f : Micro → ℝ) :=
  ∃ a, Tendsto (fun m => f m / m.lg ^ d) rises (𝓝 a)

variable {d : ℕ} {f g : Micro → ℝ} {a : ℝ}

lemma oZero (h : Tendsto f rises (𝓝 a)) : Order 0 f := ⟨_, by simpa⟩
lemma fixed0 (x : ℝ) : Order 0 (fun _ => x) := oZero tendsto_const_nhds
lemma fixed1 (x : ℝ) : Order 1 (fun _ => x) :=
  ⟨_, by simpa using tendsto_const_nhds.div_atTop lgTop⟩

lemma scale (j : ℕ) : Order j (fun m => m.lg ^ j) := by
  refine ⟨1, tendsto_const_nhds.congr (fun m => ?_)⟩
  exact (div_self (by positivity)).symm

lemma Order.add (h : Order d f) (k : Order d g) : Order d (fun m => f m + g m) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, k⟩ := k
  exact ⟨_, (h.add k).congr fun _ => (add_div ..).symm⟩

lemma Order.mul {e} (h : Order d f) (k : Order e g) :
    Order (d + e) (fun m => f m * g m) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, k⟩ := k
  exact ⟨_, (h.mul k).congr fun _ => by rw [pow_add, div_mul_div_comm]⟩

lemma Order.down (h : Order d f) (ha : 0 < a) :
    Tendsto (fun m => f m / m.M ^ a) rises (𝓝 0) := by
  obtain ⟨b, h⟩ := h
  have t : Tendsto (fun m : Micro => m.lg ^ d / m.M ^ a) rises (𝓝 0) := by
    simpa [Function.comp_def, Micro.lg] using
      (isLittleO_log_rpow_rpow_atTop d ha).tendsto_div_nhds_zero.comp mTop
  rw [← mul_zero b]
  exact (h.mul t).congr fun _ => div_mul_div_cancel₀ (by positivity)

lemma Order.bound (h : Order d f) (ha : 0 < a) : ∀ᶠ m in rises, f m ≤ m.M ^ a :=
  ((h.down ha).eventually (ge_mem_nhds zero_lt_one)).mono fun m e =>
    (div_le_one (by positivity)).mp e

lemma Order.boundNat (h : Order d f) {j : ℕ} (hj : 0 < j) : ∀ᶠ m in rises, f m ≤ m.M ^ j := by
  simpa using h.bound (Nat.cast_pos.mpr hj)

lemma Order.cubic (h : Order 1 f) : ∀ᶠ m in rises, f m ≤ m.lg ^ 3 := by
  obtain ⟨_, h⟩ := h
  have t : Tendsto (fun m => f m / m.lg ^ 3) rises (𝓝 0) := by
    simp_rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, ← div_div]
    exact h.div_atTop ((tendsto_pow_atTop (by decide)).comp lgTop)
  exact (t.eventually (ge_mem_nhds zero_lt_one)).mono fun m e =>
    (div_le_one (by positivity)).mp e

lemma ceilLinear (ha : 0 ≤ a) : Order 1 (fun m => ⌈a * m.lg⌉₊) := by
  refine ⟨a, ?_⟩
  simp only [pow_one]
  have k : Tendsto (fun m : Micro => a + 1 / m.lg) rises (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop lgTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k (fun m => ?_) (fun m => ?_)
  · exact (le_div_iff₀ m.lg_pos).mpr (Nat.le_ceil _)
  · rw [div_le_iff₀ m.lg_pos, add_mul, div_mul_cancel₀ _ m.lg_pos.ne']
    exact (Nat.ceil_lt_add_one (by positivity)).le

variable (s : AirPlan) (ι : Type) [Fintype ι]

lemma count : Order 1 (fun m => s.k m) := by
  simp only [k, drum, laps, Nat.cast_mul, Nat.cast_add]
  have hp := logP_pos s.p
  exact (fixed0 _).mul (e := 1) (((fixed0 _).mul (e := 1)
    (((ceilLinear (by positivity)).add (fixed1 _)).mul (e := 0) (fixed0 _))).add (fixed1 _))

lemma padding : Order 1 (s.pad ι) :=
  (fixed1 4).add ((fixed0 (4 * logP s.p* Fintype.card ι)).mul (e := 1) s.count)

lemma fade : Tendsto (fun m : Micro => (m.M ^ 700)⁻¹) rises (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num)).comp mTop)

lemma low : Tendsto (s.tail ι) rises (𝓝 0) := by
  unfold tail
  simpa using fade.const_mul (s.aux ι)

lemma slow : Tendsto (fun m => s.k m * s.tail ι m) rises (𝓝 0) := by
  have h := (s.count.mul (fixed0 (s.aux ι))).down (Nat.cast_pos (α := ℝ) |>.mpr (by decide : 0 < 700))
  simpa only [tail, rpow_natCast, div_eq_mul_inv, mul_assoc] using h

lemma high : Tendsto (s.gross ι) rises (𝓝 (s.main ι)) := by
  unfold gross
  simpa using (s.low ι).add_const (s.main ι)

lemma wide : ∀ᶠ m in rises, max s.K 1 * (s.p.val : ℝ) ^ s.k m ≤ m.coarse := by
  have t : Order 1 (fun m => log (max s.K 1) + s.k m * log (s.p.val : ℝ) + 3 * m.lg) := by
    have u : Order 1 Micro.lg := by simpa using scale 1
    exact ((fixed1 (log (max s.K 1))).add (s.count.mul (e := 0) (fixed0 (log s.p.val)))).add
      ((fixed0 3).mul (e := 1) u)
  filter_upwards [t.cubic] with m h
  have hp : (0 : ℝ) < s.p.val := Nat.cast_pos.mpr s.p.prop.pos
  unfold Micro.coarse Micro.bandwidth
  rw [le_div_iff₀ (by positivity), ← log_le_iff_le_exp (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow, log_pow]
  refine le_trans ?_ h
  push_cast
  gcongr
  exact (log_le_sub_one_of_pos m.lg_pos).trans (by linarith)

def target := Fintype.card ι * s.main ι * logP s.p

lemma tuned {err C} (he : 0 < err) (hc : s.target ι < C) :
    ∀ᶠ m in rises, s.Tune ι m err C := by
  have n := (s.slow ι).const_mul (Fintype.card ι : ℝ) |>.mul_const (logP s.p)
  simp only [mul_zero, zero_mul] at n
  have x := (((s.high ι).add (s.slow ι)).const_mul (Fintype.card ι : ℝ)).mul_const (logP s.p)
  simp only [add_zero] at x
  have y := (fade.const_mul 2).mul_const ((s.j : ℝ) * s.n)
    |>.const_mul s.A |>.const_mul ((s.j : ℝ) * 2 + 1)
  simp only [mul_zero, zero_mul] at y
  have g := oZero (s.high ι)
  filter_upwards [y.eventually (ge_mem_nhds (half_pos he)),
    (((fixed0 2).mul g).mul (scale 4)).bound (by norm_num : (0 : ℝ) < 1 / 10),
    s.wide, ((s.padding ι).mul g).bound (by norm_num : (0 : ℝ) < 0.0001),
    (s.padding ι).boundNat (by decide : 0 < 10),
    ((fixed0 (s.aux ι)).mul (scale 4)).boundNat (by decide : 0 < 50),
    x.eventually (ge_mem_nhds hc),
    n.eventually (ge_mem_nhds (half_pos he))]
  intro m soft room thick width speed short cap noise
  refine ⟨soft, room, thick, width, speed, short, cap, ?_⟩
  rw [mul_left_comm (s.k m : ℝ)]
  exact noise

theorem threshold {Z : Type} [Finite Z] (I : Z → Type) [∀ z, Fintype (I z)]
    {err} (he : 0 < err) :
    ∃ C, 0 < C ∧ ∃ θ : ℝ, ∀ (m : Micro), θ ≤ m.M → ∀ z, s.Tune (I z) m err C := by
  obtain ⟨b, hb⟩ := Finite.exists_le fun z => s.target (I z)
  let C := max (b + 1) 1
  have e : ∀ᶠ m in rises, ∀ z, s.Tune (I z) m err C :=
    eventually_all.mpr fun z => tuned _ _ he ((hb z).trans_lt
      ((lt_add_one b).trans_le (le_max_left _ _)))
  obtain ⟨θ, t⟩ := eventually_atTop.mp (eventually_comap.mp e)
  exact ⟨C, zero_lt_one.trans_le (le_max_right _ _), θ, fun m h => t _ h m rfl⟩

end AirPlan

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
