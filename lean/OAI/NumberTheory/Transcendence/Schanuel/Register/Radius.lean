module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Step

/-!
# Radii for matrices

A bit radius d suffices for g if dividing by 2^d makes g small;
see `DigitScale.Reach`. We translate growth bounds for entries
to radii and to step arrows.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

namespace DigitScale

variable (M : DigitScale ι)

lemma dy_congr {a b : ι → ℕ} (h : a =ᶠ[M.U] b) : M.dy a = M.dy b :=
  Germ.coe_eq.mpr (h.mono fun _ hi => congrArg _ hi)

lemma dy_sub {a b : ι → ℕ} (h : ∀ᶠ i in M.U, b i ≤ a i) :
    M.dy (a-b) = M.dy a / M.dy b := by
  rw [eq_div_iff (M.dy_ne_zero b), ← dy_add]
  exact M.dy_congr (h.mono fun _ hi => Nat.sub_add_cancel hi)

lemma sub_inv_dy (r : LogScale M.U) (a) : r.Sub ((M.dy a)⁻¹) :=
  r.sub_of_bounded (x := fun i => ((2:ℂ)^a i)⁻¹) 1 (.of_forall fun i => by
    rw [norm_inv, norm_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

lemma sub_dy_div (r : LogScale M.U) {a b : ι → ℕ} (h : ∀ᶠ i in M.U, a i ≤ b i) :
    r.Sub (M.dy a / M.dy b) := by
  simpa only [dy_sub M h, inv_div] using M.sub_inv_dy r (b-a)

lemma bound_dy (r : LogScale M.U) (a) (c : ℝ) :
    r.Bound (M.dy a) (c * Real.log 2) ↔
      ∀ᶠ i in M.U, a i ≤ c * r.height i := by
  rw [dy, LogScale.bound_seqGerm]
  apply eventually_congr
  refine .of_forall fun i => ?_
  rw [norm_pow, Complex.norm_ofNat, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow,
    mul_right_comm c, mul_le_mul_iff_left₀ (Real.log_pos (by norm_num))]

lemma mild_dy (r : LogScale M.U) (a) :
    r.Mild (M.dy a) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in M.U, a i ≤ c * r.height i := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c / Real.log 2, by positivity, by rwa [← bound_dy, div_mul_cancel₀ _ hl.ne']⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨_, mul_pos hc hl, (M.bound_dy ..).mpr h⟩

lemma sub_dy (r : LogScale M.U) (a) :
    r.Sub (M.dy a) ↔ ∀ c : ℝ, ∀ᶠ i in M.U, c * a i ≤ r.height i := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro h c
    let b := max 1 c
    have hb : 0 < b := lt_of_lt_of_le one_pos (le_max_left ..)
    filter_upwards [(M.bound_dy r a b⁻¹).mp (h _ (by positivity))] with i hi
    rw [le_inv_mul_iff₀ hb] at hi
    exact (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)).trans hi
  · intro h c hc
    rw [← div_mul_cancel₀ c hl.ne', bound_dy]
    exact (h _).mono fun _ hi => (inv_mul_le_iff₀ (div_pos hc hl)).mp hi

lemma slack_iff (d) : M.Slack d ↔ M.K.Mild (M.dy d) := (M.mild_dy ..).symm

lemma fringe_iff (d) : M.Fringe d ↔ M.abyss.Sub (M.dy d) := (M.sub_dy M.abyss d).symm

lemma Slack.dy {M : DigitScale ι} {d} (h : M.Slack d) : M.K.Mild (M.dy d) :=
  (M.slack_iff d).mp h

lemma Fringe.dy {M : DigitScale ι} {d} (h : M.Fringe d) : M.abyss.Sub (M.dy d) :=
  (M.fringe_iff d).mp h

/-- A radius for g relative to small entries. -/
def Reach (d : ι → ℕ) (g : Matrix α β (UltraGerm M.U ℂ)) : Prop :=
  M.Small ((M.dy d)⁻¹ • g)

variable {M} {d e : ι → ℕ} {g : Matrix α β (UltraGerm M.U ℂ)}

lemma reach_zero : M.Reach 0 g ↔ M.Small g := by rw [Reach, dy_zero, inv_one, one_smul]

lemma Reach.mono (h : M.Reach d g) (he : ∀ᶠ i in M.U, d i ≤ e i) : M.Reach e g := by
  intro i j
  have hd := h i j
  rw [Matrix.smul_apply, smul_eq_mul] at hd ⊢
  rw [show (M.dy e)⁻¹ = M.dy d / M.dy e * (M.dy d)⁻¹ by
    rw [div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ (M.dy_ne_zero d), mul_one], mul_assoc]
  exact (M.sub_dy_div _ he).mul hd

lemma Reach.ratio (h : M.Reach d g) {s t : ι → ℕ} (h' : ∀ᶠ i in M.U, t i + d i ≤ s i) :
    M.Small ((M.dy t / M.dy s) • g) := by
  rw [← inv_div, ← dy_sub M (h'.mono fun _ hi => (Nat.le_add_right ..).trans hi)]
  exact h.mono (h'.mono fun _ hi => by rw [Pi.sub_apply]; omega)

lemma Reach.arrow_step [StateSpace.Facts] [Facts] [Finite α] [Finite β]
    (h : M.Reach d g) (n : ι → ℕ) {s t : ι → ℕ} (h' : ∀ᶠ i in M.U, t i + d i ≤ s i) :
    Register.Arrow g (Register.step M.toScaledFamily n β s) (Register.step M.toScaledFamily n α t) :=
  Register.arrow_step M n (h.ratio h')

variable [Finite α] [Finite β]

lemma exists_reach {r : LogScale M.U} {q} (h : r.All q g) (one : r.Good q (1 : UltraGerm M.U ℂ)) :
    ∃ d, r.Good q (M.dy d) ∧ M.Reach d g := by
  obtain ⟨f,rfl⟩ := matrixGerm_surjective M.U g
  let F : Option (α × β) → ι → ℂ
    | none, _ => 1
    | some (a,b), i => f i a b
  have good : ∀ j, r.Good q (seqGerm M.U (F j))
    | none => one
    | some (a,b) => h a b
  obtain ⟨j,hj⟩ := Finite.exists_max fun j => seqGerm M.U (fun i => ‖F j i‖)
  choose d hd bd using fun i =>
    exists_nat_pow_near (le_max_left 1 ‖F j i‖) (show (1:ℝ) < 2 by norm_num)
  refine ⟨d, (good j).mono ?_, fun a b => ?_⟩
  · apply Germ.coe_le.mpr
    filter_upwards [Germ.coe_le.mp (hj none)] with i hi
    change ‖(1:ℂ)‖ ≤ _ at hi
    rw [norm_one] at hi
    rw [Function.comp_apply, norm_pow, Complex.norm_ofNat]
    exact (hd i).trans (max_le hi le_rfl)
  · refine M.K.log.sub_of_bounded (x := fun i => (2 ^ d i)⁻¹ * f i a b) 2 ?_
    filter_upwards [Germ.coe_le.mp (hj (some (a,b)))] with i hi
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, inv_mul_le_iff₀ (by positivity),
      ← pow_succ]
    exact hi.trans ((le_max_right ..).trans (bd i).le)

lemma Wide.reach (h : M.Wide g) : ∃ d, M.Fringe d ∧ M.Reach d g :=
  let ⟨d,hd,r⟩ := exists_reach h M.abyss.sub_one
  ⟨d,(M.fringe_iff d).mpr hd,r⟩

lemma Slim.reach (h : M.Slim g) : ∃ d, M.Slack d ∧ M.Reach d g :=
  let ⟨d,hd,r⟩ := exists_reach h M.K.mild_one
  ⟨d,(M.slack_iff d).mpr hd,r⟩

lemma Wide.reach_half (h : M.Wide g) : M.Reach M.half g :=
  let ⟨_,hd,r⟩ := h.reach
  r.mono hd.le_half

end DigitScale

variable [StateSpace.Facts] [DigitScale.Facts]
variable {M : DigitScale ι}

namespace FullRegister

open Register Growth.LimitState

variable [Finite α] [Finite β] {x : FullRegister M α} {y : FullRegister M β}
variable {g : Matrix β α (UltraGerm M.U ℂ)} {d e : ι → ℕ}

/-! ### Suppression -/

lemma arrow_boxed (hx : Boxed d x) (hy : Boxed e y) (hd : ∀ᶠ i in M.U, d i ≤ M.N i)
    (hg : M.Small (M.dy (d+e) • g)) :
    Arrow g x y := by
  refine Arrow.weaken (arrow_step M M.width ?_) hx.2 hy.1
  rw [M.dy_sub hd, M.dy_add, div_div_eq_mul_div, mul_assoc,
    mul_div_cancel_left₀ _ (M.dy_ne_zero _), mul_comm, ← M.dy_add]
  exact hg

lemma arrow_tiny (hx : Tight x) (hy : Tight y) (hg : M.K.All .tiny g) :
    Arrow g x y := by
  obtain ⟨d,hd,hx⟩ := hx
  obtain ⟨e,he,hy⟩ := hy
  exact arrow_boxed hx hy hd.fringe.le_N (fun i j =>
    (((hd.add he).dy.mul_tiny (hg i j)).toLow.stepDn M.sep).ofTiny)

lemma arrow_abyss (hx : Padded x) (hy : Padded y) (hg : M.abyss.All .low g) :
    Arrow g x y := by
  obtain ⟨d,hd,hx⟩ := hx
  obtain ⟨e,he,hy⟩ := hy
  exact arrow_boxed hx hy hd.le_N (fun i j =>
    (((hd.add he).dy.mul_low (hg i j)).stepDn M.deep_log).ofTiny)

end FullRegister

namespace Register

open Growth.LimitState

variable [Finite α]

lemma arrow_iff_of_sub [Finite β] {n} {x : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β}
    {g h : Matrix β α (UltraGerm M.U ℂ)} (hd : Arrow (g - h) x y) :
    Arrow g x y ↔ Arrow h x y :=
  ⟨fun a => by simpa only [sub_sub_cancel] using a.sub hd,
    fun a => by simpa only [sub_add_cancel] using hd.add a⟩

/-! ### Composition between step bounds -/

variable [Fintype β] [Finite γ]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix γ β (UltraGerm M.U ℂ)}

lemma arrow_mul_iff {n s t : ι → ℕ}
    {x : Register M.toScaledFamily n α} {z : Register M.toScaledFamily n γ}
    (hh : M.Small ((M.dy t / M.dy n) • h)) (hg : M.Reach s g)
    (hx : x ≤ step M.toScaledFamily n α s) (hz : step M.toScaledFamily n γ t ≤ z) :
    Arrow (h * g) x z ↔ Map (fun i w => q n g i (q n h i w)) z x := by
  have err := (map_steps ((M.quasi_q ..).sub ((M.quasi_q ..).comp (M.quasi_q ..)))
    (M.blockThin_error hg hh)).weaken hz hx
  exact ⟨fun a => (a.map.sub err).congr (fun _ _ => sub_sub_cancel ..),
    fun a => (err.add a).congr (fun _ _ => sub_add_cancel ..)⟩

lemma Arrow.mul_steps {n s t : ι → ℕ}
    {x : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β} {z : Register M.toScaledFamily n γ}
    (b : Arrow h y z) (a : Arrow g x y)
    (hh : M.Small ((M.dy t / M.dy n) • h)) (hg : M.Reach s g)
    (hx : x ≤ step M.toScaledFamily n α s) (hz : step M.toScaledFamily n γ t ≤ z) :
    Arrow (h * g) x z :=
  (arrow_mul_iff hh hg hx hz).mpr (a.map.comp b.map)

variable {x : FullRegister M α} {y : FullRegister M β} {z : FullRegister M γ}

lemma arrow_mul_wide_iff (hh : M.Wide h) (hg : M.Wide g)
    (hx : x ≤ step M.toScaledFamily M.width α (M.N - M.half))
    (hz : step M.toScaledFamily M.width γ (M.N + M.half) ≤ z) :
    Arrow (h * g) x z ↔ Map (fun i w => q M.width g i (q M.width h i w)) z x := by
  refine arrow_mul_iff (hh.reach_half.ratio (.of_forall fun i => ?_))
    (hg.reach_half.mono (.of_forall fun i => ?_)) hx hz
  · rw [Pi.add_apply, DigitScale.width, DigitScale.half]; omega
  · rw [Pi.sub_apply, DigitScale.half]; omega

lemma Arrow.mul_wide (b : Arrow h y z) (a : Arrow g x y)
    (hh : M.Wide h) (hg : M.Wide g)
    (hx : x.Padded) (hz : z.Padded) : Arrow (h * g) x z :=
  (arrow_mul_wide_iff hh hg hx.half.2 hz.half.1).mpr (a.map.comp b.map)

end Register

end OAI.NumberTheory.Transcendence.Schanuel
