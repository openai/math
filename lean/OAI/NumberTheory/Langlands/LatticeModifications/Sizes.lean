module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rows
public import OAI.NumberTheory.Langlands.LatticeModifications.Faster
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Size bounds for slow parameters
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Real
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

lemma all_big {P : Micro → Prop}
    (h : ∀ {I : Type} {U : UFrame I} {m : I → Micro}, BigMicro U m → ∀ᶠ i in U.f, P (m i)) :
    ∀ᶠ i in comap Micro.M atTop, P i :=
  mem_iff_ultrafilter.mpr (fun g hg =>
    h (U := ⟨g⟩) (m := id) (map_le_iff_le_comap.mpr hg))

namespace Micro

/-- Numerical size facts, uniform on all worker leaves. -/
structure Sizes (m : Micro) (ε : ℝ) : Prop where
  trunc : (m.trunc : ℝ) ≤ m.lg ^ ε
  leaf : (Fintype.card m.Leaf : ℝ) ≤ m.lg ^ ε
  recut : (Fintype.card m.Recut : ℝ) ≤ m.lg ^ ε
  exp (j : m.Recut) : Real.exp j.val ≤ m.lg ^ ε
  frac (w : m.Worker) : m.lg ^ (-ε) ≤ m.frac w
  prob (j : m.Recut) : m.lg ^ (-ε) ≤ m.prob j.val

end Micro

namespace Chassis

structure Sizes (h : Chassis c) (x : Chip) (m : Micro) (ε : ℝ) : Prop extends m.Sizes ε where
  row (l : m.Leaf) : (Fintype.card (h.Row m l) : ℝ) ≤ m.lg ^ ε
  worker (w : m.Worker) (r) :
    h.wt x m (some w) r ∈ Set.Icc (m.lg ^ (4-ε)) (m.lg ^ (4+ε))

end Chassis

private theorem probZ (m : Micro) : m.probZ ≤ Fintype.card m.Recut := by
  unfold Micro.probZ Micro.Recut
  rw [Fintype.card_coe]
  simpa using Finset.sum_le_sum (s := m.recuts)
    (fun j hj => show exp (-j/2) ≤ 1 from
      exp_le_one_iff.mpr (by have := (m.recut_bounds hj).1; linarith))

namespace BigMicro

variable {I : Type*} {U : UFrame I} {m : I → Micro} (b : BigMicro U m) {ε : ℝ}
include b

private lemma recutSize (e : 0 < ε) :
    ∀ᶠ i in U.f, (Fintype.card (m i).Recut : ℝ) ≤ (m i).lg ^ ε := by
  simp only [Micro.Recut, Fintype.card_coe]
  growth unfold [Micro.trunc]
    [b.scale.1,e,Eventually.of_forall (f := U.f) (fun i => (m i).card_recuts_le)]

lemma microscopic (e : 0 < ε) :
    ∀ᶠ i in U.f, (m i).Sizes ε := by
  have s := b.scale.1
  have ht : ∀ᶠ i in U.f, ((m i).trunc : ℝ) ≤ (m i).lg ^ ε := by
    growth unfold [Micro.trunc] [s,e]
  have hl : ∀ᶠ i in U.f, (Fintype.card (m i).Leaf : ℝ) ≤ (m i).lg ^ ε := by
    simp only [Micro.card_leaf]
    growth unfold [Micro.trunc] [s,e]
  have hf : ∀ᶠ i in U.f, ∀ w, (m i).lg ^ (-ε) ≤ (m i).frac w := by
    refine U.eventually_forall.mpr fun w => ?_
    growth unfold [Micro.frac, Micro.trunc]
      [s,e,Eventually.of_forall (f := U.f) (fun i => (w i).1.isLt)]
  have hj : ∀ᶠ i in U.f, ∀ j : (m i).Recut,
      exp j.val ≤ (m i).lg ^ ε ∧ (m i).lg ^ (-ε) ≤ (m i).prob j.val := by
    refine U.eventually_forall.mpr fun j => ?_
    have r := Eventually.of_forall (f := U.f) fun i =>
      And.intro ((m i).recut_bounds (j i).property).2
        (And.intro (probZ (m i)) (m i).probZ_pos)
    apply Eventually.and
    · growth unfold [Micro.trunc] [s,e,r]
    · growth unfold [Micro.prob, Micro.trunc] [s,e,r,recutSize b (half_pos e)]
  filter_upwards [ht,hl,hf,hj,recutSize b e] with i t l f j r using
    ⟨t,l,r,fun y => (j y).1,f,fun y => (j y).2⟩

private lemma workerLower (x : Chip) (c : ClockData Leg)
    (w : ∀ i, (m i).Worker) (j : ∀ i, (m i).Recut) (e : 0 < ε) :
    ∀ᶠ i in U.f,
      (m i).lg ^ (4-ε) ≤ (m i).wt (c.workerW x (m i) (w i) (j i).val) := by
  have h := (b.microscopic (show 0 < ε/4 by positivity)).mono fun i s =>
    And.intro (s.frac (w i)) (And.intro (s.prob (j i))
      ((m i).recut_bounds (j i).property).1)
  have v : 0 < Fintype.card c.Variant := Fintype.card_pos
  have t : ∀ᶠ i in U.f, (m i).lg ^ (4-ε) ≤ c.workerW x (m i) (w i) (j i).val := by
    growth unfold [ClockData.workerW, ClockData.variantWidth, Micro.workerAmp]
      [b.scale.1,e,h,v,x.width_pos]
  exact t.mono fun i g => g.trans ((m i).le_wt (by positivity))

private lemma workerUpper (x : Chip) (c : ClockData Leg)
    (w : ∀ i, (m i).Worker) (j : ∀ i, (m i).Recut) (e : 0 < ε) :
    ∀ᶠ i in U.f,
      (m i).wt (c.workerW x (m i) (w i) (j i).val) ≤ (m i).lg ^ (4+ε) := by
  have h := (b.microscopic (half_pos e)).mono fun i s =>
    And.intro (s.exp (j i)) ((m i).prob_le (j i).property)
  have v : 0 < Fintype.card c.Variant := Fintype.card_pos
  have f : ∀ᶠ i in U.f, 0 < (m i).frac (w i) ∧ (m i).frac (w i) ≤ 2 := by
    apply Eventually.and
    · exact Eventually.of_forall fun i => by positivity
    growth unfold [Micro.frac, Micro.trunc] [b.scale.1]
  have t : ∀ᶠ i in U.f,
      c.workerW x (m i) (w i) (j i).val * (1+exp (-(m i).M)) ≤ (m i).lg ^ (4+ε) := by
    growth unfold [ClockData.workerW, ClockData.variantWidth, Micro.workerAmp]
      [b.scale,e,h,f,v,x.width_pos]
  exact t.mono fun i g => ((m i).wt_le (by positivity)).trans g

lemma sizes (h : Chassis c) (x : Chip) (e : 0 < ε) :
    ∀ᶠ i in U.f, h.Sizes x (m i) ε := by
  have hw : ∀ᶠ i in U.f, ∀ w : (m i).Worker, ∀ j : (m i).Recut,
      (m i).wt (c.workerW x (m i) w j.val) ∈
        Set.Icc ((m i).lg ^ (4-ε)) ((m i).lg ^ (4+ε)) :=
    U.eventually_forall.mpr fun w => U.eventually_forall.mpr fun j =>
      (workerLower b x c w j e).and (workerUpper b x c w j e)
  have s := b.scale.1
  have hr₁ : ∀ᶠ i in U.f, (Fintype.card h.ScannerRow : ℝ) ≤ (m i).lg ^ ε := by growth [s,e]
  have hr₂ : ∀ᶠ i in U.f, (Fintype.card (c.WorkerRow (m i)) : ℝ) ≤ (m i).lg ^ ε := by
    simp only [ClockData.WorkerRow, Fintype.card_prod]
    growth [s,e,recutSize b (half_pos e)]
  filter_upwards [b.microscopic e,hr₁,hr₂,hw] with i hi w₁ w₂ w
  refine ⟨hi, ?_, fun l r => w l r.2.2⟩
  rintro (_|_)
  · exact w₁
  · exact w₂

end BigMicro

lemma Chassis.sizes (h : Chassis c) (x : Chip) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ m in comap Micro.M atTop, h.Sizes x m ε :=
  all_big fun b => b.sizes h x e

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications.BigMicro
open Filter

variable {I : Type*} {U : UFrame I} {m : I → Micro} (b : BigMicro U m) (x : Chip)
include b

lemma smoothW :
    ∀ᶠ i in U.f,
      (m i).lg^(-50 : ℝ) ≤ (m i).wt (x.smoothW (m i)) ∧
      (m i).wt (x.smoothW (m i)) ≤ (m i).lg^(-48 : ℝ) := by
  have wt := Eventually.of_forall (f := U.f) fun i =>
    And.intro ((m i).le_wt (x.smoothW_pos (m i))) ((m i).wt_le (x.smoothW_pos (m i)))
  apply Eventually.and <;> growth unfold [Chip.smoothW] [b.scale,b.amp x,wt]

lemma detW :
    ∀ᶠ i in U.f,
      (m i).M^(-1.99 : ℝ) ≤ (m i).wt (x.detW (m i)) ∧
      (m i).wt (x.detW (m i)) ≤ (m i).M^(-1.98999 : ℝ) := by
  have wt := Eventually.of_forall (f := U.f) fun i =>
    And.intro ((m i).le_wt (x.detW_pos (m i))) ((m i).wt_le (x.detW_pos (m i)))
  apply Eventually.and <;> growth unfold [Chip.detW] [b.scale,b.amp x,wt]

lemma oscW :
    ∀ᶠ i in U.f,
      (m i).lg^(-3000 : ℝ) ≤ (m i).wt (x.oscW (m i)) ∧
      (m i).wt (x.oscW (m i)) ≤ (m i).lg^(-2998 : ℝ) := by
  have wt := Eventually.of_forall (f := U.f) fun i =>
    And.intro ((m i).le_wt (x.oscW_pos (m i))) ((m i).wt_le (x.oscW_pos (m i)))
  apply Eventually.and <;> growth unfold [Chip.oscW] [b.scale,b.amp x,wt]

lemma lightweight {Leg : Type} [Fintype Leg] {c : ClockData Leg} (h : Chassis c) :
    ∀ᶠ i in U.f, ∀ l, x.leafAmp (m i) l ≤ 1 ∧
      ∑ r, h.wt x (m i) l r ≤ (m i).lg^6 := by
  have amp : ∀ᶠ i in U.f, x.amp (m i) ≤ 1 ∧ (m i).workerAmp ≤ 1 :=
    (by apply Eventually.and <;> growth unfold [Micro.workerAmp] [b.scale, b.amp x])
  have ws : ∀ᶠ i in U.f, (m i).wt (x.smoothW (m i)) ≤ (m i).lg^5 := by
    growth [b.scale, b.smoothW x]
  have wd : ∀ᶠ i in U.f, (m i).wt (x.detW (m i)) ≤ (m i).lg^5 := by
    growth [b.scale, b.detW x]
  have wo : ∀ᶠ i in U.f, (m i).wt (x.oscW (m i)) ≤ (m i).lg^5 := by
    growth [b.scale, b.oscW x]
  filter_upwards [amp,ws,wd,wo,b.sizes h x zero_lt_one] with i a u v w s l
  constructor
  · cases l <;> [exact a.1; exact a.2]
  calc
    _ ≤ ∑ _r : h.Row (m i) l, (m i).lg^5 := by
      apply Finset.sum_le_sum
      cases l with
      | none =>
        rintro (_|(_|_)) _ <;> [exact u; exact v; exact w]
      | some j =>
        intro r _
        exact_mod_cast (s.worker j r).2
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ' _ 5]
      exact mul_le_mul_of_nonneg_right (by simpa using s.row l) (by positivity)

end OAI.NumberTheory.Langlands.LatticeModifications.BigMicro

namespace OAI.NumberTheory.Langlands.LatticeModifications.Micro

variable (m : Micro)

lemma sum_frac_one_bit (b : Bool) :
    ∑ j : Fin m.trunc, m.frac (j,b) = 1/2 := by
  simp only [frac, ← inv_pow]
  simp only [pow_add, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv, Fin.sum_univ_eq_sum_range (fun j => (2:ℝ)⁻¹ ^ j), geom_sum_eq (by norm_num)]
  have h : (2:ℝ)⁻¹ ^ m.trunc < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) m.trunc_pos.ne'
  apply (div_eq_iff (sub_ne_zero.mpr h.ne')).2
  ring

lemma sum_frac : ∑ w, m.frac w = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool, sum_frac_one_bit, sum_frac_one_bit]
  norm_num

end OAI.NumberTheory.Langlands.LatticeModifications.Micro
