module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Stop-loss version of P1 Gaussian moment estimate

A `Cloud` is the scalar law data from a unit-variance
independent-additive family of flags. Use the slot switch width
inequality with the excess (outside [−n,n]) as tail test at n
slots. Its L¹ norm there controls n times the single-slot L¹
norm at threshold 2n, by an elementary convexity argument. This
replaces the disjoint-events argument in P1 and still gives the
stated moment.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory

namespace OAI.NumberTheory.Langlands.Separation

structure Cloud where
  μ : ℕ → Measure ℝ
  prob : ∀ k, IsProbabilityMeasure (μ k)
  lp : ∀ k, MemLp (fun x => x) 2 (μ k)
  mean : ∀ k, ∫ x, x ∂μ k = 0
  var : ∀ k, ∫ x, x^2 ∂μ k = k
  add : ∀ k m, ((μ k).prod (μ m)).map (fun z => z.1 + z.2) = μ (k+m)

attribute [instance] Cloud.prob

namespace Cloud

def excess (r x : ℝ) := x - max (-r) (min r x)

theorem monotone_excess (r : ℝ) : Monotone (excess r) := by
  intro x y h
  unfold excess
  grind

theorem excess_sub (r x y : ℝ) : |excess r x - excess r y| ≤ |x-y| := by
  unfold excess
  grind

theorem abs_excess {r : ℝ} (h : 0 ≤ r) (x : ℝ) : |excess r x| = max 0 (|x|-r) := by
  unfold excess
  grind

@[fun_prop] theorem excess_continuous (r : ℝ) : Continuous (excess r) := by
  unfold excess
  fun_prop

variable (P : Cloud)

def switch (n : ℕ) (r : ℝ) : ℝ :=
  ∫ z, |excess r z.1 - excess r z.2| ∂(P.μ n).prod (P.μ n)

def edge (n : ℕ) (r : ℝ) : ℝ :=
  ∫ z, |excess r (z.1 + z.2) - excess r z.1| ∂(P.μ (n-1)).prod (P.μ 1)

def Width (C : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ T : ℝ, 0 < T →
    P.switch n n ≤ C * √n * (T * P.edge n n + 1/T^7)

theorem int (k : ℕ) : Integrable (fun x => x) (P.μ k) := (P.lp k).integrable (by norm_num)

variable {r : ℝ}

private theorem int_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X : α → ℝ} (hX : Integrable X μ) (hr : 0 ≤ r) :
    Integrable (fun x => excess r (X x)) μ := by
  refine hX.abs.mono' ((excess_continuous r).comp_aestronglyMeasurable hX.1) ?_
  refine .of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_excess hr]
  exact max_le (abs_nonneg _) (sub_le_self _ hr)

def loss (k : ℕ) (r : ℝ) : ℝ := ∫ x, |excess r x| ∂P.μ k

theorem loss_nonneg (k : ℕ) (r : ℝ) : 0 ≤ P.loss k r := integral_nonneg fun _ => abs_nonneg _

private def shield (r x : ℝ) := 1 - x^2 / r^2

private theorem int_shield (k : ℕ) : Integrable (shield r) (P.μ k) :=
  (integrable_const _).sub ((P.lp k).integrable_sq.div_const _)

private theorem avg_shield (hr : 2 ≤ r) {k : ℕ} (hk : k ≤ r) :
    1/2 ≤ ∫ x, shield r x ∂P.μ k := by
  unfold shield
  rw [integral_sub (integrable_const _) ((P.lp k).integrable_sq.div_const _),
      integral_div, P.var]
  simp only [integral_const, probReal_univ, one_smul]
  have : (k:ℝ) / r^2 ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  linarith

private theorem shield_le (x : ℝ) : shield r x ≤ 1 := sub_le_self _ (by positivity)

private theorem shield_nonpos (hr : 0 < r) {x : ℝ} (hx : r ≤ |x|) :
    shield r x ≤ 0 := by
  apply sub_nonpos.mpr
  rw [one_le_div (by positivity), ← sq_abs x]
  gcongr

private theorem inside (hr : 0 < r) {x : ℝ} (hx : |x| ≤ r) : excess r x = 0 := by
  rw [← abs_eq_zero, abs_excess hr.le, max_eq_left (sub_nonpos.mpr hx)]

private theorem loss_le_switch (hr : 2 ≤ r) {n : ℕ} (hn : n ≤ r) :
    P.loss n r * (1/2) ≤ P.switch n r := by
  have hp : 0 < r := by positivity
  refine (mul_le_mul_of_nonneg_left (P.avg_shield hr hn) (P.loss_nonneg ..)).trans ?_
  rw [loss, ← integral_prod_mul]
  have hi := int_comp (P.int n) hp.le
  refine integral_mono (hi.abs.mul_prod (P.int_shield _))
    ((hi.comp_fst _).sub (hi.comp_snd _)).abs ?_
  rintro ⟨x,y⟩
  change |excess r x| * shield r y ≤ |excess r x - excess r y|
  rcases le_total r |y| with hy|hy
  · exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (shield_nonpos hp hy)).trans (abs_nonneg _)
  rw [inside hp hy, sub_zero]
  exact mul_le_of_le_one_right (abs_nonneg _) (shield_le _)

private theorem conditional (hr : 0 < r) (x : ℝ) :
    |excess r x| + shield r x * P.loss 1 (2*r)
      ≤ ∫ y, |excess r (x+y)| ∂P.μ 1 := by
  have hi := (int_comp ((integrable_const x).add (P.int 1)) hr.le).abs
  rcases le_total |x| r with hx | hx
  · rw [inside hr hx, abs_zero, zero_add]
    refine (mul_le_of_le_one_left (P.loss_nonneg ..) (shield_le _)).trans ?_
    have hr' : 0 ≤ 2*r := by positivity
    refine integral_mono (int_comp (P.int 1) hr').abs hi fun y => ?_
    rw [abs_excess hr', abs_excess hr.le]
    exact max_le_max_left _ (by grind)
  · refine (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (shield_nonpos hr hx)
      (P.loss_nonneg ..))).trans ?_
    let s : ℝ := if x < 0 then -1 else 1
    calc
      _ = ∫ y, |excess r x| + s*y ∂P.μ 1 := by
        rw [integral_add (integrable_const _) ((P.int 1).const_mul _),
            integral_const_mul, P.mean]; simp
      _ ≤ _ := by
        refine integral_mono ((integrable_const _).add ((P.int 1).const_mul _)) hi ?_
        intro y
        dsimp only
        rw [abs_excess hr.le, abs_excess hr.le]
        dsimp [s]; split <;> simp only [neg_mul, one_mul] <;> grind

private theorem loss_step (hr : 2 ≤ r) {k : ℕ} (hk : k ≤ r) :
    P.loss k r + (1/2) * P.loss 1 (2*r) ≤ P.loss (k+1) r := by
  have hp : 0 < r := by positivity
  refine (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (P.avg_shield hr hk) (P.loss_nonneg ..))).trans ?_
  have hi := (int_comp (P.int k) hp.le).abs
  have hj := (P.int_shield (r:=r) k).mul_const (P.loss 1 (2*r))
  have ha := (int_comp (((P.int k).comp_fst _).add ((P.int 1).comp_snd _)) hp.le).abs
  rw [loss, ← integral_mul_const, ← integral_add hi hj]
  conv_rhs => rw [loss]
  dsimp only [Pi.add_apply] at ha
  rw [← P.add, integral_map (by fun_prop) (by fun_prop),
    integral_prod _ ha]
  exact integral_mono (hi.add hj) ha.integral_prod_left (P.conditional hp)

private theorem many_loss (hr : 2 ≤ r) {n : ℕ} (hn : n ≤ r) :
    n * ((1/2) * P.loss 1 (2*r)) ≤ P.loss n r := by
  induction n with
  | zero => simpa using P.loss_nonneg 0 r
  | succ n ih =>
    have h : (n:ℝ) ≤ r := le_trans (by exact_mod_cast Nat.le_succ n) hn
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add (ih h) le_rfl).trans (P.loss_step hr h)

private theorem edge_pt (hr : 0 < r) (x y : ℝ) :
    |excess r (x+y) - excess r x|
      ≤ (2*y^2 / r) + (x^2 * (1 + y^2)) * (4/r^2) := by
  have hl := excess_sub r (x+y) x
  rw [add_sub_cancel_left] at hl
  rcases le_total r (2*|y|) with hy | hy
  · have : |y| ≤ 2*y^2 / r := by
      rw [le_div_iff₀ hr, ← sq_abs y]
      nlinarith [mul_le_mul_of_nonneg_left hy (abs_nonneg y)]
    exact hl.trans (this.trans (le_add_of_nonneg_right (by positivity)))
  rcases le_total r (2*|x|) with hx | hx
  · refine hl.trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), show
      x^2 * (1 + y^2) * 4 = (1+y^2) * (2*|x|)^2 by rw [mul_pow, sq_abs]; ring]
    have : |y| ≤ 1+y^2 := by nlinarith [sq_abs y]
    gcongr
  rw [inside hr (by grind : |x+y| ≤ r), inside hr (by linarith : |x| ≤ r),
      sub_self, abs_zero]
  positivity

private theorem edge_bound (n : ℕ) (hn : 0 < n) :
    P.edge n n ≤ 10 / n := by
  have hp : 0 < (n:ℝ) := by positivity
  have i := P.int (n-1)
  have h := (((P.lp 1).integrable_sq.const_mul 2).div_const n).comp_snd (P.μ (n-1))
  have hj := (((P.lp (n-1)).integrable_sq.mul_prod
    ((integrable_const 1).add (P.lp 1).integrable_sq)).mul_const (4/(n:ℝ)^2))
  refine (integral_mono ?_ (h.add hj) fun z => edge_pt hp z.1 z.2).trans ?_
  · exact ((int_comp ((i.comp_fst _).add ((P.int 1).comp_snd _)) hp.le).sub
      ((int_comp i hp.le).comp_fst _)).abs
  dsimp only [Pi.add_apply] at hj ⊢
  rw [integral_add h hj, integral_fun_snd (fun y : ℝ => 2*y^2/n), integral_div,
    integral_const_mul, P.var, integral_mul_const,
    integral_prod_mul (fun x : ℝ => x^2) (fun y => 1+y^2),
    integral_add (integrable_const _) (P.lp 1).integrable_sq, P.var, P.var]
  simp [Nat.cast_sub (show 1 ≤ n from hn)]
  field_simp; linarith

variable {C : ℝ}

theorem loss_decay (hC : 0 ≤ C) (hw : P.Width C) (q : ℕ) (hq : 2 ≤ q) :
    P.loss 1 (2 * q^8) ≤ 44*C / q^11 := by
  have qp : 0 < (q:ℝ) := by positivity
  let n := q^8
  have nq : (n:ℝ) = q^8 := by simp [n]
  have hn : 0 < n := by unfold n; positivity
  have hb : 2 ≤ (n:ℝ) := by
    rw [nq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq : 2 ≤ (q:ℝ)) _)
  have hsw : P.switch n n ≤ 11*C / q^3 := by
    calc
      _ ≤ _ := hw n hn q qp
      _ ≤ C * √n * ((q:ℝ) * (10/n) + 1/(q:ℝ)^7) := by
        gcongr; exact P.edge_bound n hn
      _ = _ := by
        rw [show √n = (q:ℝ)^4 by
          rw [nq, show (q:ℝ)^8 = ((q:ℝ)^4)^2 by ring, Real.sqrt_sq (by positivity)]]
        rw [nq]; field_simp; ring
  have h := (P.loss_le_switch hb (le_refl _)).trans hsw
  have hh := P.many_loss hb (le_refl _)
  rw [nq] at h hh
  rw [le_div_iff₀ (by positivity)] at h ⊢
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (q:ℝ)^3 by positivity)]

private def cap (q x : ℝ) : ℝ := min (|x|^(9/4:ℝ)) ((2*q)^18)

private theorem cap_step {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    cap (2*q) x ≤ cap q x + (4^18 * q^10) * |excess (2*q^8) x| := by
  unfold cap
  rcases le_total |x| ((2*q)^8) with hx | hx
  · have h := Real.rpow_le_rpow (abs_nonneg _) hx (by norm_num : (0:ℝ) ≤ 9/4)
    rw [← Real.rpow_natCast_mul (by positivity)] at h
    norm_num at h
    rw [min_eq_left h]
    exact le_add_of_le_of_nonneg (min_le_left _ _) (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ((min_le_right _ _).trans ?_)
  have h : q^8 ≤ |excess (2*q^8) x| := by
    rw [abs_excess (by positivity)]
    apply le_max_of_le_right
    nlinarith [pow_nonneg hq 8]
  calc
    _ = (4^18*q^10)*q^8 := by ring
    _ ≤ _ := by gcongr

private theorem cap_nonneg (q x : ℝ) : 0 ≤ cap q x := by unfold cap; positivity

private theorem int_cap (q : ℝ) : Integrable (cap q) (P.μ 1) := by
  refine (integrable_const ((2*q)^18)).mono' (by unfold cap; fun_prop (disch:=positivity)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (cap_nonneg ..)]
  exact min_le_right _ _

private theorem avg_cap (hC : 0 ≤ C) (hw : P.Width C) (n : ℕ) :
    ∫ x, cap (2*2^n) x ∂P.μ 1 ≤ 4^18 * (1 + 44*C*(1-1/2^n)) := by
  induction n with
  | zero =>
    refine (integral_mono (P.int_cap _) (integrable_const _) fun x => min_le_right _ _).trans ?_
    norm_num
  | succ n ih =>
    rw [pow_succ']
    let q : ℝ := 2*2^n
    have qp : 0 < q := by unfold q; positivity
    have hi := (int_comp (P.int 1) (by positivity : 0 ≤ 2*q^8)).abs.const_mul (4^18*q^10)
    refine (integral_mono (P.int_cap _) ((P.int_cap _).add hi) (cap_step qp.le)).trans ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (P.int_cap _) hi, integral_const_mul, ← loss]
    have h := P.loss_decay hC hw (2*2^n) (by nlinarith [Nat.one_le_two_pow (n:=n)])
    push_cast at h
    refine (add_le_add ih (mul_le_mul_of_nonneg_left h (by positivity))).trans ?_
    dsimp [q]; field_simp; apply le_of_eq; ring

def momentBound (C : ℝ) : ℝ := 4^18 * (1+44*C)

open scoped Topology ENNReal

theorem moment (hC : 0 ≤ C) (hw : P.Width C) :
    Integrable (fun x => |x|^(9/4:ℝ)) (P.μ 1) ∧
    ∫ x, |x|^(9/4:ℝ) ∂P.μ 1 ≤ momentBound C := by
  let f (n : ℕ) (x : ℝ) := ENNReal.ofReal (cap (2*2^n) x)
  have lim (x : ℝ) : liminf (fun n => f n x) atTop = ENNReal.ofReal (|x|^(9/4:ℝ)) := by
    have h : Tendsto (fun n : ℕ => (2*(2*2^n):ℝ)^18) atTop atTop := by
      exact (tendsto_pow_atTop (by decide : 18 ≠ 0)).comp
        (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop
          (by norm_num : (0:ℝ) < 2)).const_mul_atTop (by norm_num))
    apply Tendsto.liminf_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually (eventually_ge_atTop (|x|^(9/4:ℝ)))] with n hn
    exact (congrArg ENNReal.ofReal (min_eq_left hn)).symm
  have hf : ∫⁻ x, ENNReal.ofReal (|x|^(9/4:ℝ)) ∂P.μ 1 ≤ ENNReal.ofReal (momentBound C) := by
    simp_rw [← lim]
    refine (lintegral_liminf_le' fun n => (P.int_cap _).aestronglyMeasurable.aemeasurable.ennreal_ofReal).trans ?_
    refine (liminf_le_limsup ..).trans (limsup_le_of_le (by isBoundedDefault) (.of_forall fun n => ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal (P.int_cap _) (.of_forall (cap_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    refine (P.avg_cap hC hw n).trans ?_
    unfold momentBound
    gcongr _ * (_ + ?_)
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  have hp : ∀ᵐ x ∂P.μ 1, 0 ≤ |x|^(9/4:ℝ) := .of_forall fun x => by positivity
  have hi : Integrable (fun x => |x|^(9/4:ℝ)) (P.μ 1) := by
    refine ⟨by fun_prop (disch:=positivity), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hp]
    exact hf.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rwa [← ofReal_integral_eq_lintegral_ofReal hi hp, ENNReal.ofReal_le_ofReal_iff (by
    unfold momentBound; positivity)] at hf

end Cloud

end OAI.NumberTheory.Langlands.Separation
