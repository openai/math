module

public import OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Loss
public import OAI.NumberTheory.Transcendence.Tensor.Price.Basic

/-!
# Parameter and alphabet size estimates for the two-gate sensor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo

open Filter

lemma log_two_half : 1/2 ≤ Real.log 2 := by
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

lemma two_rpow_le_exp {x : ℝ} (hx : 0 ≤ x) : (2:ℝ)^x ≤ Real.exp x := by
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
  exact mul_le_of_le_one_left hx (by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

namespace Levels

/-- Reference scale for alphabet sizes. -/
def D (p : Levels) (m : ℕ) : ℝ := 2 ^ (p.A * m)

lemma D_pow (p : Levels) (m k : ℕ) :
    p.D m ^ k = 2 ^ (p.A * m * k) := (Real.rpow_mul_natCast (by norm_num) _ _).symm

lemma D_pos (p : Levels) (m : ℕ) : 0 < p.D m := by unfold D; positivity

namespace Valid

variable {p : Levels} (h : p.Valid)
include h

lemma C_pos : 0 < p.C := lt_of_lt_of_le (by norm_num) h.dim
lemma k_pos : 0 < p.k := lt_of_lt_of_le (by norm_num) h.scale
lemma A_pos : 0 < p.A := lt_of_lt_of_le (by norm_num) h.allowance

lemma P_bound : 10000 * (p.C + p.b + p.h) ≤ p.P := by
  have hz : 1 ≤ p.C + p.b + p.h := by linarith [h.dim, h.bread, h.hexchange]
  unfold P
  linarith [le_self_pow₀ hz (by decide : (2:ℕ) ≠ 0)]

lemma P_large : 10000 ≤ p.P := by
  linarith [h.dim, h.bread, h.hexchange, h.P_bound]
lemma P_pos : 0 < p.P := by linarith [h.P_large]

lemma G_gain : 10^6 * p.P ≤ p.η * p.G := (div_le_iff₀' h.gap).mp h.gain
lemma G_pos : 0 < p.G :=
  (div_pos (mul_pos (by norm_num) h.P_pos) h.gap).trans_le h.gain

lemma G_bound : 10^6 * p.P ≤ p.G :=
  h.G_gain.trans (mul_le_of_le_one_left h.G_pos.le h.gap_le)

lemma G_large : 10000 ≤ p.G := by linarith [h.G_bound, h.P_large]

lemma lg_k_pos : 0 < lg p.k :=
  Real.logb_pos (by norm_num) (by linarith [h.scale])

lemma γ_pos : 0 < p.γ := div_pos h.G_pos h.lg_k_pos
lemma height_pos : 0 < ht p.γ := by
  unfold ht; have := h.γ_pos; positivity

lemma slope_k : p.γ * lg p.k = p.G :=
  div_mul_cancel₀ _ h.lg_k_pos.ne'

lemma R_mul : p.R * p.η = 10^6 * p.P * p.A :=
  div_mul_cancel₀ _ h.gap.ne'

lemma R_pos : 0 < p.R := div_pos
  (mul_pos (mul_pos (by norm_num) h.P_pos) h.A_pos) h.gap

lemma R_bound : 10^6 * p.A ≤ p.R := by
  calc
    _ ≤ 10^6 * p.P * p.A :=
      mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by norm_num) (by linarith [h.P_large])) h.A_pos.le
    _ = p.R * p.η := h.R_mul.symm
    _ ≤ p.R := mul_le_of_le_one_right h.R_pos.le h.gap_le

lemma R_large : 10^6 ≤ p.R := by linarith [h.allowance, h.R_bound]

lemma R_one : 1 ≤ p.R := by linarith [h.R_large]

lemma lg_C_nonneg : 0 ≤ lg p.C :=
  Real.logb_nonneg (by norm_num) (by linarith [h.dim])

lemma lg_C_le : lg p.C ≤ 2*p.C := by
  rw [lg, Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  linarith [Real.log_le_sub_one_of_pos h.C_pos,
    mul_le_mul_of_nonneg_left log_two_half h.C_pos.le]

lemma lg_J_nonneg : 0 ≤ lg p.J :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast h.cat)

lemma D_cofinal : Tendsto p.D atTop atTop :=
  (tendsto_rpow_atTop_of_base_gt_one _ (by norm_num)).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop h.A_pos)

end Valid
end Levels

namespace Shape

variable {p : Levels} {s : Shape p} {m : ℕ}

structure Bounds (s : Shape p) (m : ℕ) : Prop where
  pValid : p.Valid
  valid : s.Valid m
  m_one : (1:ℝ) ≤ m
  D_large : 10000 ≤ p.D m
  J_le : p.J ≤ p.D m
  M_le : s.M ≤ p.D m
  C_le : p.C ≤ p.D m
  rise_le : (2:ℝ) ^ (1/ht p.γ) ≤ p.D m

lemma eventually_bounds (h : p.Valid) :
    ∀ᶠ m in atTop, ∀ s : Shape p, s.Valid m → s.Bounds m := by
  have e r := h.D_cofinal.eventually (eventually_ge_atTop r)
  filter_upwards [eventually_ge_atTop 1, e 10000, e p.J, e (p.C*p.k^(p.b+p.h)),
    e p.C, e ((2:ℝ) ^ (1/ht p.γ))] with m hm hD hJ hM hC hr s hs
  exact ⟨h, hs, by exact_mod_cast hm, hD, hJ, hs.M_le.trans hM, hC, hr⟩

namespace Bounds

variable (h : s.Bounds m)
include h

lemma m_pos : 0 < (m : ℝ) := lt_of_lt_of_le zero_lt_one h.m_one
lemma m_nonneg : 0 ≤ (m : ℝ) := h.m_pos.le

lemma D_one : 1 ≤ p.D m := (by norm_num : (1:ℝ) ≤ 10000).trans h.D_large
lemma D_nonneg : 0 ≤ p.D m := zero_le_one.trans h.D_one

lemma A_mul : 1 ≤ p.A * m :=
  one_le_mul_of_one_le_of_one_le ((by norm_num : (1:ℝ) ≤ 2).trans h.pValid.allowance) h.m_one

lemma N_pos : 0 < s.N := lt_of_lt_of_le zero_lt_one h.valid.N_one
lemma M_pos : 0 < s.M := lt_of_lt_of_le zero_lt_one h.valid.M_one
lemma NM : 0 ≤ s.N * s.M := mul_nonneg h.N_pos.le h.M_pos.le

lemma lg_N_nonneg : 0 ≤ lg s.N := Real.logb_nonneg (by norm_num) h.valid.N_one
lemma lg_M_nonneg : 0 ≤ lg s.M := Real.logb_nonneg (by norm_num) h.valid.M_one

lemma entry : Fintype.card s.Entry ≤ p.D m := h.valid.size_le

lemma state (i : Bool) : Fintype.card (s.State i) ≤ p.D m := by
  rw [Fintype.card_fin]
  exact (h.valid.state_le i).trans h.valid.N_le

lemma mid : Fintype.card s.Mid ≤ p.D m := by
  rw [Fintype.card_fin]
  exact h.valid.middle_le.trans h.valid.N_le

lemma out_ (i : Bool) : Fintype.card (s.Out i) ≤ p.D m := by
  rw [Fintype.card_fin]
  exact (h.valid.out_le i).trans h.M_le

lemma in_ (i : Bool) : Fintype.card (s.In i) ≤ p.D m := by
  rw [Fintype.card_fin]
  exact (h.valid.in_le i).trans h.M_le

lemma row (i : Bool) : Fintype.card (s.Row i) ≤ p.D m ^ 2 := by
  rw [Fintype.card_prod, Nat.cast_mul, sq]
  exact mul_le_mul (h.state i) (h.out_ i) (by positivity) h.D_nonneg

lemma col (i : Bool) : Fintype.card (s.Col i) ≤ p.D m ^ 2 := by
  rw [Fintype.card_prod, Nat.cast_mul, sq]
  exact mul_le_mul h.mid (h.in_ i) (by positivity) h.D_nonneg

lemma route : Fintype.card s.Route ≤ p.D m ^ 8 := by
  simp only [Route, Seam, StatePair, Memory, Fintype.card_prod, Fintype.card_pi,
    Nat.cast_mul, Fintype.prod_bool]
  rw [Fintype.card_fin p.J]
  set d := p.D m
  rw [show d^8 = d*d*((d*d)*(d*d))*(d*d) by ring]
  have hd : 0 ≤ d := h.D_nonneg
  gcongr
  · exact h.state _
  · exact h.state _
  · exact h.out_ _
  · exact h.in_ _
  · exact h.out_ _
  · exact h.in_ _
  · exact h.J_le
  · exact h.J_le

lemma plug (x : Site) : Fintype.card (s.Plug x) ≤ p.D m ^ 4 := by
  cases x with
  | chord i => exact (h.state i).trans (le_self_pow₀ h.D_one (by decide))
  | rail i =>
    change (Fintype.card (s.Out i × Fin p.J) : ℝ) ≤ _
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_fin p.J]
    exact (mul_le_mul (h.out_ i) h.J_le (by positivity) h.D_nonneg).trans
      (by rw [← sq]; exact pow_le_pow_right₀ h.D_one (by decide))
  | hub =>
    change (Fintype.card (∀ i, s.In i × Fin p.J) : ℝ) ≤ _
    rw [Fintype.card_pi, Nat.cast_prod, Fintype.prod_bool]
    simp only [Fintype.card_prod, Nat.cast_mul]
    rw [Fintype.card_fin p.J, show (4:ℕ)=2+2 from rfl, pow_add, sq]
    have := h.D_nonneg
    gcongr <;> first | exact h.in_ _ | exact h.J_le

end Bounds

/-- A common symbol on each label. -/
abbrev Assignment (s : Shape p) := ∀ I, s.Symbol I

instance sym_nonempty (s : Shape p) (I : Label) : Nonempty (s.Symbol I) :=
  ⟨⟨0, s.alphabet_pos I⟩⟩

def diag (a : s.Assignment) : s.Entry := fun I _ => a I

lemma diag_injective : Function.Injective (diag (s := s)) :=
  fun _ _ h => funext fun I => congrFun (congrFun h I) (Classical.arbitrary _)

lemma diag_surjective_atSite (x : Site) :
    Function.Surjective (fun a : s.Assignment => s.atSite (diag a) x) := by
  intro l
  refine ⟨fun I => if h : x ∈ I.val then l ⟨I, h⟩ else Classical.arbitrary _, ?_⟩
  funext I
  exact dite_eq_left I.property

lemma Y_diag (a : s.Assignment) : s.Y (diag a) = 1 := by simp [Y, diag]

lemma Y_off {e : s.Entry} (h : e ∉ Set.range (diag (s := s))) : s.Y e = 0 := by
  obtain ⟨I, hI⟩ : ∃ I, ¬ (∀ i j, e I i = e I j) := by
    by_contra! he
    exact h ⟨fun I => e I (Classical.arbitrary _), funext fun I => funext fun _ => he I _ _⟩
  exact Finset.prod_eq_zero (Finset.mem_univ I) (ite_eq_right hI)

lemma sq_Y (s : Shape p) : ∑ e, ‖s.Y e‖^2 = Fintype.card s.Assignment := by
  rw [← Fintype.sum_of_injective _ diag_injective (fun _ => 1)]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · intro e he; simp [Y_off he]
  · simp [Y_diag]

lemma site_card : Fintype.card Site = 5 := by decide

namespace Bounds

variable (h : s.Bounds m)
include h

lemma assignment : Fintype.card s.Assignment ≤ p.D m :=
  le_trans (Nat.cast_le.mpr (Fintype.card_le_of_injective _ diag_injective)) h.entry

lemma loc (x) : Fintype.card (s.Local x) ≤ p.D m :=
  le_trans (Nat.cast_le.mpr (Fintype.card_le_of_surjective _ (diag_surjective_atSite x)))
    h.assignment

lemma raw : Fintype.card s.Raw ≤ p.D m ^ 6 := by
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma,
    Fintype.card_bool, Nat.cast_mul, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Nat.cast_ofNat]
  calc
    _ ≤ 2 * ((∑ _ : Bool, p.D m ^ 5) + ∑ _ : Site, p.D m ^ 5) := by
      refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun i _ => ?_)
        (Finset.sum_le_sum fun x _ => ?_)) (by norm_num)
      · rw [Fintype.card_prod, Nat.cast_mul]
        refine (mul_le_mul (h.row i) (h.col i) (by positivity) (sq_nonneg _)).trans ?_
        rw [← pow_add]
        exact pow_le_pow_right₀ h.D_one (by decide)
      · rw [Fintype.card_prod, Nat.cast_mul, pow_succ']
        exact mul_le_mul (h.loc x) (h.plug x) (by positivity) h.D_nonneg
    _ = 14 * p.D m ^ 5 := by
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
        Fintype.card_bool, site_card, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ p.D m * p.D m ^ 5 :=
      mul_le_mul_of_nonneg_right (by linarith [h.D_large]) (pow_nonneg h.D_nonneg _)
    _ = _ := (pow_succ' _ _).symm

lemma cell_expansion (l : s.Cells) :
    ∑ i : Fin l.num, (Fintype.card (l.c i).Plan : ℝ) ≤ p.D m ^ 5 := by
  let w (i : Fin l.num) := ((l.c i).n : ℝ) * (l.c i).r
  have wn (i) : 0 ≤ w i := by dsimp [w]; positivity
  have ws : ∑ i, w i ≤ p.D m ^ 2 := by
    rw [sq]
    exact l.volume.trans (mul_le_mul h.C_le h.valid.N_le h.N_pos.le h.D_nonneg)
  have wi (i) : w i ≤ p.D m ^ 2 :=
    le_trans (Finset.single_le_sum (fun i _ => wn i) (Finset.mem_univ i)) ws
  have d (i) : (l.c i).D ≤ p.D m := by
    apply le_trans _ h.rise_le
    rw [← Real.logb_le_iff_le_rpow (by norm_num)
      (Nat.cast_pos.mpr (l.c i).D_pos)]
    exact (le_div_iff₀' h.pValid.height_pos).mpr (l.rise i)
  calc
    _ ≤ ∑ i, w i * p.D m ^ 2 * p.D m := by
      refine Finset.sum_le_sum fun i _ => ?_
      have e : (Fintype.card (l.c i).Plan : ℝ) = w i * w i * (l.c i).D := by
        simp only [Cell.Plan, Cell.N, Cell.U, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, w]
        ring
      rw [e]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (wi i) (wn i)) (d i)
        (by positivity) (mul_nonneg (wn i) (sq_nonneg _))

    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, show (5:ℕ)=2+2+1 from rfl,
        pow_succ _ (2+2), pow_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ws (sq_nonneg _)) h.D_nonneg

end Bounds

/-! ## Arithmetic budgets

Spend a multiplicity margin comparable to `1/R^2` on terminal moves;
on bridge `j` spend `1/j^2` of that (allowing the same order also
for box interpolation). Products margin × precision are therefore
always ample.
-/

namespace Budget

def unit (p : Levels) : ℝ := (1 / p.R^2)/8

def main (p : Levels) (j : ℕ) : ℝ := (4 - 4/j) * unit p

def grid (p : Levels) (j : ℕ) : ℝ := main p j + unit p / j^2

variable {j : ℕ}

lemma first (p : Levels) : main p 1 = 0 := by simp [main]

lemma pos (h : p.Valid) : 0 < unit p := by
  unfold unit; have := h.R_pos; positivity

lemma terminal (h : p.Valid) (hj : 1 ≤ j) : unit p ≤ 1 / p.R^2 - grid p j := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hu := pos h
  have hg : grid p j ≤ 4 * unit p + unit p :=
    add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hu.le)
      (div_le_self hu.le (one_le_pow₀ hj'))
  rw [show 1/p.R^2 = 8 * unit p by unfold unit; ring]
  linarith

lemma bridge (h : p.Valid) (hj : 1 ≤ j) :
    unit p ≤ (main p (j+1) - grid p j) * j^2 := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 := zero_lt_one.trans_le hj'
  unfold grid main
  push_cast
  rw [show ((4 - 4 / ((j:ℝ) + 1)) * unit p -
      ((4 - 4 / j) * unit p + unit p / (j:ℝ)^2)) * j^2 =
        (4 * j / (j + 1) - 1) * unit p by field_simp; ring]
  refine le_mul_of_one_le_left (pos h).le ?_
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  linarith

/-- Arithmetic comparison. `u` will be 1 or `j^2`, `δ` the margin. -/
lemma room (h : s.Bounds m) {u δ d H : ℝ}
    (hδ : unit p ≤ δ * u) (hd : 0 < d) (hH : 1 ≤ H) :
    p.A*m*6 + (p.R^5 * m) + 4 + (H*m + p.A*m*10) <
      δ * (d/2 * ((p.R^20 * (1+H) / d * m) * u / 2)) := by
  have hz := h.pValid
  have hr := hz.R_pos
  have hone := hz.R_one
  have hm := h.m_pos
  have H0 := (zero_lt_one.trans_le hH)

  have e : 16*p.A+4 < p.R^5 := lt_of_lt_of_le (by
    show _ < p.R; linarith [hz.allowance, hz.R_bound]) (le_self_pow₀ hone (by decide))
  calc
    _ < (2*p.R^5 + H)*m := by
        linarith [h.m_one, mul_lt_mul_of_pos_right e hm]
    _ ≤ (2*p.R^5)*(1+H)*m := by
        rw [mul_add (2*p.R^5), mul_one]
        exact mul_le_mul_of_nonneg_right (by
          gcongr
          exact le_mul_of_one_le_left H0.le
            (by linarith [one_le_pow₀ (n := 5) hone])) hm.le
    _ ≤ p.R^18/32 * (1+H) * m := by
        gcongr
        rw [le_div_iff₀ (by norm_num), show (18:ℕ)=13+5 from rfl, pow_add,
          mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          (le_trans (by show _ ≤ p.R; linarith [hz.R_large]) (le_self_pow₀ hone (by decide)))
          (by positivity)
    _ = unit p * (p.R^20 / 4 * (1+H) * m) := by
        unfold unit; field_simp; norm_num
    _ ≤ (δ*u) * (p.R^20 / 4 * (1+H) * m) :=
        mul_le_mul_of_nonneg_right hδ (by positivity)
    _ = _ := by field_simp; ring

lemma boxes (h : p.Valid) (hj : 1 ≤ j) (degree : ℕ) :
    ∀ᶠ m in atTop, ∃ W : ℕ, 0 < W ∧ W ≤ threshold m ∧
      (W:ℝ)^degree ≤ p.D m ∧
      main p j + 2 * degree / W ≤ grid p j := by
  have hu : 0 < unit p / (j:ℝ)^2 := by have := pos h; positivity
  obtain ⟨W, hw⟩ := exists_nat_gt (2 * degree / (unit p / (j:ℝ)^2))
  have hw0 := lt_of_le_of_lt (by positivity) hw
  have ht : Tendsto threshold atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one _ (by norm_num)).comp
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop (W : ℝ)),
    h.D_cofinal.eventually (eventually_ge_atTop ((W:ℝ)^degree))] with m ht hd
  refine ⟨W, by exact_mod_cast hw0, ht, hd, ?_⟩
  unfold grid
  rw [add_le_add_iff_left]
  exact (div_le_iff₀ hw0).mpr ((div_lt_iff₀' hu).mp hw).le

end Budget

end Shape
end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
