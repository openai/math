module

public import OAI.NumberTheory.Langlands.Search.Check

/-!
# Prices on the finite-height sublattice

For one move we work in units set by an arbitrary positive price.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper

open Finset

/-- A finite probability vector. -/
structure Draw where
  I : Type
  [fin : Fintype I]
  w : I → ℝ
  nonneg (i : I) : 0 ≤ w i
  sum_one : ∑ i, w i = 1

attribute [instance] Draw.fin

namespace Draw
variable (d : Draw)

def avg (f : d.I → ℝ) := ∑ i, d.w i * f i

theorem avg_mono {f g} (h : ∀ i, f i ≤ g i) : d.avg f ≤ d.avg g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (d.nonneg i))

theorem avg_const (c : ℝ) : d.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, d.sum_one, one_mul]

theorem avg_sub (f g : d.I → ℝ) : d.avg (fun i => f i - g i) = d.avg f - d.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (c : ℝ) (f : d.I → ℝ) :
    d.avg (fun i => c * f i) = c * d.avg f := by
  simp only [avg,mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm ..)

theorem avg_sum {J : Type} [Fintype J] (f : J → d.I → ℝ) :
    ∑ j, d.avg (f j) = d.avg (fun i => ∑ j, f j i) := by
  simp only [avg,mul_sum]
  exact sum_comm

end Draw

structure Bank (S : Type) [CompleteLattice S] where
  h : S → EReal
  M : ℝ
  budget : IsBudget h
  pos : 0 < M

namespace Bank
variable {S : Type} [CompleteLattice S] (b : Bank S) {u v : S}

def OK (u : S) : Prop := b.h u < ⊤

def cost (u : S) : ℝ := (b.h u).toReal / b.M

theorem nn (u) : 0 ≤ b.cost u :=
  div_nonneg (EReal.toReal_nonneg (b.budget.nonneg u)) b.pos.le

theorem ok_price (hu : b.OK u) : b.h u = ↑(b.M * b.cost u) := by
  rw [cost, mul_div_cancel₀ _ b.pos.ne']
  exact (EReal.coe_toReal hu.ne (lt_of_lt_of_le (by simp) (b.budget.nonneg u)).ne').symm

theorem cap {r : ℝ} (h : b.h u ≤ ↑(b.M * r)) : b.OK u ∧ b.cost u ≤ r := by
  have hu : b.OK u := h.trans_lt (EReal.coe_lt_top _)
  rw [b.ok_price hu, EReal.coe_le_coe_iff, mul_le_mul_iff_right₀ b.pos] at h
  exact ⟨hu,h⟩

theorem ok_bot : b.OK ⊥ := by simp [OK,b.budget.bot]

theorem cost_bot : b.cost ⊥ = 0 := by simp [cost,b.budget.bot]

theorem both (hu : b.OK u) (hv : b.OK v) : b.OK (u ⊓ v) ∧ b.OK (u ⊔ v) := by
  have h := b.budget.submod u v
  rw [b.ok_price hu, b.ok_price hv, ← EReal.coe_add] at h
  have lt := h.trans_lt (EReal.coe_lt_top _)
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (b.budget.nonneg _)) lt,
    lt_of_le_of_lt (le_add_of_nonneg_left (b.budget.nonneg _)) lt⟩

theorem ok_inf (hu : b.OK u) (hv : b.OK v) : b.OK (u ⊓ v) := (b.both hu hv).1

theorem ok_sup (hu : b.OK u) (hv : b.OK v) : b.OK (u ⊔ v) := (b.both hu hv).2

def gain (u v) := b.cost u + b.cost v - (b.cost (u ⊓ v) + b.cost (u ⊔ v))

theorem of_pay (hu : b.OK u) (hv : b.OK v) {r : ℝ}
    (hr : b.h (u ⊓ v) + b.h (u ⊔ v) + (r : EReal) ≤ b.h u + b.h v) :
    r ≤ b.M * b.gain u v := by
  rw [b.ok_price hu, b.ok_price hv, b.ok_price (b.ok_inf hu hv), b.ok_price (b.ok_sup hu hv)]
    at hr
  simp only [← EReal.coe_add,EReal.coe_le_coe_iff] at hr
  unfold gain
  linarith

theorem gain_nn (hu : b.OK u) (hv : b.OK v) : 0 ≤ b.gain u v := by
  have := b.of_pay (r := 0) hu hv (by simpa using b.budget.submod u v)
  exact nonneg_of_mul_nonneg_right this b.pos

theorem submod (hu : b.OK u) (hv : b.OK v) :
    b.cost (u ⊓ v) + b.cost (u ⊔ v) ≤ b.cost u + b.cost v :=
  sub_nonneg.mp (b.gain_nn hu hv)

variable {L : Type} [CompleteLattice L] [Ranked S] {H : Score L → Score S}
variable {budget err T : ℝ} {pred : Score L → Score L → Prop}

/-- Bank-normalized averaging form of `Check`. -/
def Checked (H : Score L → Score S) (T err : ℝ)
    (d : Draw) (F G : d.I → Score L) : Prop :=
  ∀ {u v}, b.OK u → b.OK v → ∀ {a c : ℝ}, a ≤ c →
    d.avg (fun j => T * (charge u v (H (F j)) (H (G j)) a c - err)) ≤ b.gain u v

theorem checked (ht : 0 < T) (hb : b.M * T ≤ budget)
    (pay : canPay H b.h budget err pred) :
    ∃ (d : Draw) (F G : d.I → Score L),
      (∀ j, pred (F j) (G j)) ∧ b.Checked H T err d F G := by
  obtain ⟨I,fi,w,F,G,hw,hs,p,ch⟩ := pay
  let s := ∑ j, w j
  have ts : b.M * T ≤ s := hb.trans hs
  have sp : 0 < s := (mul_pos b.pos ht).trans_le ts
  let d : Draw := {
    I := I
    w j := w j / s
    nonneg j := div_nonneg (hw j) sp.le
    sum_one := by rw [← sum_div, div_self sp.ne']
  }
  refine ⟨d,F,G,p,?_⟩
  intro u v hu hv a c hac
  let f j := charge u v (H (F j)) (H (G j)) a c - err
  have bound : ∑ j, w j * f j ≤ b.M * b.gain u v :=
    b.of_pay hu hv (ch u v a c hac)
  change (∑ j, w j / s * (T * f j)) ≤ b.gain u v
  have eq (j) : w j / s * (T * f j) = T * (w j * f j) / s := by ring
  simp_rw [eq]
  rw [← sum_div, ← mul_sum, div_le_iff₀ sp]
  calc
    _ ≤ T * (b.M * b.gain u v) := mul_le_mul_of_nonneg_left bound ht.le
    _ = b.gain u v * (b.M * T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ts (b.gain_nn hu hv)

/-- Pay using a uniform charge estimate. -/
theorem simple (ht : 0 < T) (hb : b.M * T ≤ budget)
    (pay : canPay H b.h budget err pred)
    (hu : b.OK u) (hv : b.OK v)
    {a c : ℝ} (hac : a ≤ c) {r : ℝ}
    (bound : ∀ F G, pred F G → r ≤ charge u v (H F) (H G) a c) :
    T * (r - err) ≤ b.gain u v := by
  obtain ⟨d,F,G,p,ch⟩ := b.checked ht hb pay
  apply le_trans _ (ch hu hv hac)
  rw [← d.avg_const (T * (r - err))]
  exact d.avg_mono (fun j => mul_le_mul_of_nonneg_left
    (sub_le_sub (bound _ _ (p j)) le_rfl) ht.le)

end Bank
end OAI.NumberTheory.Langlands.Search.Upper
end
end

/-!
## Rules for adjoining many cuts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper.Bank

open Finset

variable {S : Type} [CompleteLattice S] [Ranked S] (b : Bank S)
  {base x y : S} {c e f : ℝ}

/-- Adding x at or above `base` lowers cost at rate c per rank, with error e. -/
structure Rate (base : S) (c e : ℝ) (x : S) : Prop where
  ok : b.OK x
  saving (u : S) : b.OK u → base ≤ u →
    b.cost (u ⊔ x) + c * gap x u ≤ b.cost u + e

theorem rate_sup (hx : b.Rate base c e x) (hy : b.Rate base c f y) :
    b.Rate base c (e+f) (x ⊔ y) := by
  refine ⟨b.ok_sup hx.ok hy.ok, ?_⟩
  intro u hu h
  have eq : gap (x ⊔ y) u = gap x u + gap y (u ⊔ x) := by
    rw [gap_eq,gap_eq,gap_eq,sup_comm x u,sup_comm _ u,sup_comm y _,sup_assoc]
    ring
  rw [eq,← sup_assoc,mul_add]
  linarith [hx.saving u hu h, hy.saving _ (b.ok_sup hu hx.ok) (h.trans le_sup_left)]

theorem rate_family {I : Type} (s : Finset I) (X : I → S)
    (h : ∀ i ∈ s, b.Rate base c e (X i)) :
    b.Rate base c (#s * e) (s.sup X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty,Nat.cast_zero,zero_mul,sup_empty]
    exact ⟨b.ok_bot, by intros; simp [gap_eq_zero.mpr bot_le]⟩
  | insert i s hi ih =>
    rw [sup_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact b.rate_sup (h i (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem cheap (hx : b.OK x) (h : b.cost x ≤ e) : b.Rate ⊥ 0 e x := by
  refine ⟨hx, fun u hu _ => ?_⟩
  linarith [b.submod hu hx,b.nn (u ⊓ x)]

theorem cheap_family {I : Type} (s : Finset I) (X : I → S)
    (h : ∀ i ∈ s, b.h (X i) ≤ ↑(b.M * e)) :
    b.OK (s.sup X) ∧ b.cost (s.sup X) ≤ #s * e := by
  have r := b.rate_family s X (fun i hi => b.cheap (b.cap (h i hi)).1 (b.cap (h i hi)).2)
  exact ⟨r.ok, by simpa [b.cost_bot] using r.saving _ b.ok_bot le_rfl⟩

theorem matched (hx : b.OK x) (up : b.cost x ≤ rk x + e)
    (low : ∀ v ≤ x, b.OK v → rk v ≤ b.cost v + f) :
    b.Rate ⊥ (-1) (e+f) x := by
  refine ⟨hx, fun u hu _ => ?_⟩
  rw [gap,inf_comm]
  linarith [low _ inf_le_right (b.ok_inf hu hx),b.submod hu hx]

/-- Rewriting the matched rate as difference bound over a subcut. -/
theorem diff (hx : b.Rate ⊥ (-1) e x) (hy : b.OK y) (h : y ≤ x) :
    b.cost x + rk y ≤ b.cost y + rk x + e := by
  have hs := hx.saving y hy bot_le
  rw [gap,inf_eq_right.mpr h,sup_eq_right.mpr h] at hs
  linarith

/-- Staircase of savings. Each j is independently usable and pays for
all previous steps too; so going backwards and paying only on new
portions suffices to cover the total. -/
theorem staircase (hc : 0 ≤ c) (X : ℕ → S) (k : ℕ)
    (h : ∀ j ∈ range k, b.Rate base ((j+1)*c) e (X j)) :
    ∀ u, b.OK u → base ≤ u →
      c * ∑ j ∈ range k, gap (X j) u ≤ b.cost u + k*e := by
  induction k with
  | zero =>
    intros u _ _
    simpa using b.nn u
  | succ k ih =>
    intro u hu hb
    have hk := h k (mem_range.mpr (Nat.lt_succ_self _))
    have hh := ih (fun j hj => h j (range_mono (Nat.le_succ _) hj))
      _ (b.ok_sup hu hk.ok) (hb.trans le_sup_left)
    have cmp (j) (_ : j ∈ range k) : gap (X j) u ≤ gap (X j) (u ⊔ X k) + gap (X k) u := by
      apply (gap_triangle (X j) (u ⊔ X k) u).trans
      rw [gap_eq (u ⊔ X k), gap_eq (X k), sup_comm u (X k), sup_assoc, sup_idem]
    have s := sum_le_sum cmp
    rw [sum_add_distrib,sum_const, card_range, nsmul_eq_mul] at s
    rw [sum_range_succ,Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left s hc,hk.saving u hu hb]

open MeasureTheory

/-- The charge captures almost the full rank increment if u and v
approximately contain the compared levels (one opposite incidence). -/
theorem full_charge {u v : S} {F G : Score S} {a c : ℝ} (hac : a ≤ c)
    (hF : gap (F.ge a) u ≤ e) (hG : gap v (G.ge c) ≤ f) :
    (c-a) * (gap v u - e - f) ≤ charge u v F G a c := by
  have anti : Antitone (fun y => rk (v ⊓ G.ge y)) :=
    fun _ _ hy => rk_mono (inf_le_inf_left _ (G.ge_antitone hy))
  have h : (∫ _ in a..c, rk v - f) ≤ (∫ y in a..c, rk (v ⊓ G.ge y)) :=
    intervalIntegral.integral_mono_on hac intervalIntegrable_const
      (anti.intervalIntegrable) (fun y hy => le_trans (by unfold gap at hG; linarith) (anti hy.2))
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  rw [gap, inf_comm, charge]
  linarith [mul_le_mul_of_nonneg_left hF (sub_nonneg.mpr hac)]

theorem collect {L : Type} [CompleteLattice L] {H : Score L → Score S}
    {T budget err : ℝ} {pred : Score L → Score L → Prop}
    (tp : 0 < T) (t1 : T ≤ 1) (hb : b.M * T ≤ budget)
    (pay : canPay H b.h budget err pred)
    (hx : b.OK x) (hy : b.OK y) {d : ℝ} (hd : 0 ≤ d) (err_le : err ≤ d)
    {a c} (hac : a ≤ c) (w1 : c - a ≤ 1)
    (hit : ∀ F G, pred F G →
      gap ((H F).ge a) x ≤ d ∧ gap y ((H G).ge c) ≤ d) :
    T * (c-a) * gap y x ≤ b.gain x y + 3 * d := by
  have h := b.simple tp hb pay hx hy hac
    (fun F G h => full_charge hac (hit F G h).1 (hit F G h).2)
  have tw : T * (c-a) ≤ 1 :=
    (mul_le_of_le_one_right tp.le w1).trans t1
  linarith [mul_le_mul_of_nonneg_left err_le tp.le,
    mul_le_mul_of_nonneg_right tw hd,mul_le_mul_of_nonneg_right t1 hd]

theorem unit_charge (u v : S) (F G : Score S) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    t * charge u v F G a (a+1/t) = gap v u - gap (F.ge a) u
      - ∫ y in (0:ℝ)..1, gap v (G.ge (a+y/t)) := by
  have anti : Antitone (fun y => rk (v ⊓ G.ge (a+y/t))) := by
    intro x y h
    exact rk_mono (inf_le_inf_left _ (G.ge_antitone (by gcongr)))
  unfold charge gap
  rw [intervalIntegral.integral_sub intervalIntegrable_const anti.intervalIntegrable,
    intervalIntegral.integral_const,
    intervalIntegral.integral_comp_div (fun y => rk (v ⊓ G.ge (a+y))) ht.ne',
    intervalIntegral.integral_comp_add_left (fun y => rk (v ⊓ G.ge y)) a,
    zero_div,add_zero, smul_eq_mul, smul_eq_mul, inf_comm u v]
  field_simp
  ring

end OAI.NumberTheory.Langlands.Search.Upper.Bank
