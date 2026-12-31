module

public import OAI.NumberTheory.Langlands.Price.Covariance
public import OAI.NumberTheory.Langlands.Price.Propagation

/-!
# Scalar expenses relative to mass
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open Filter Set Topology

variable {C : TriCat.{0}} {P Q : Price C} {t u : C → ℝ} {a b : ℝ}

/-- A nonnegative expense on objects, bounded by a multiple of mass. -/
structure Expense (P : Price C) (t : C → ℝ) : Prop where
  nonneg (X) : 0 ≤ t X
  bound : ∃ a, ∀ X, t X ≤ a * P.mass X

namespace Expense

lemma isLeast (h : P.Expense t) :
    IsLeast {a | 0 ≤ a ∧ ∀ X, t X ≤ a * P.mass X} (P.best t) := by
  exact ⟨HasBound.spec h.bound, fun _ w => best_le w.1 w.2⟩

lemma best_nonneg (h : P.Expense t) : 0 ≤ P.best t := h.isLeast.1.1

lemma le (h : P.Expense t) (X : C) : t X ≤ P.best t * P.mass X := h.isLeast.1.2 X

lemma best_le (h : P.Expense t) (ha : 0 ≤ a) (b : ∀ X, t X ≤ a * P.mass X) :
    P.best t ≤ a := h.isLeast.2 ⟨ha,b⟩

lemma at_best (h : P.Expense t) (b : P.best t ≤ a) (X : C) : t X ≤ a * P.mass X :=
  (h.le X).trans (mul_le_mul_of_nonneg_right b (P.mass_nonneg X))

lemma compare (h : P.Expense t) (k : Q.Expense u) (c : P.Close Q a)
    (hb : 0 ≤ b) (e : ∀ X, |u X - t X| ≤ b * P.mass X) :
    (P.best t - b) / Real.exp a ≤ Q.best u ∧
      Q.best u ≤ (P.best t + b) * Real.exp a := by
  have hp := h.best_nonneg
  have kp := k.best_nonneg
  constructor
  · rw [div_le_iff₀ (Real.exp_pos _), sub_le_iff_le_add]
    refine h.best_le (by positivity) fun X => ?_
    linarith [(abs_le.mp (e X)).1, (k.le X).trans (mul_le_mul_of_nonneg_left (c.mass X) kp)]
  · refine k.best_le (by positivity) fun X => ?_
    linarith [(abs_le.mp (e X)).2, h.le X, mul_le_mul_of_nonneg_left (c.mass' X) (add_nonneg hp hb)]

end Expense

lemma BddCharge.expense {E : Type*} [NormedAddCommGroup E] {A : C → E}
    (h : P.BddCharge A) : P.Expense (fun X => ‖A X‖) where
  nonneg _ := norm_nonneg _
  bound := let ⟨k,_,b⟩ := h.bound; ⟨k,b⟩

lemma tendsto_best {ι : Type*} {l : Filter ι} {p : ι → Price C} {f : ι → C → ℝ}
    (tp : Tendsto p l (𝓝 P)) (h : P.Expense t) (k : ∀ᶠ i in l, (p i).Expense (f i))
    (e : ∀ ε > 0, ∀ᶠ i in l, ∀ X, |f i X - t X| ≤ ε * P.mass X) :
    Tendsto (fun i => (p i).best (f i)) l (𝓝 (P.best t)) := by
  have x : Tendsto (fun d => (P.best t - d) / Real.exp d) (𝓝[>] 0) (𝓝 (P.best t)) := by
    have : ContinuousAt (fun d => (P.best t - d) / Real.exp d) 0 := by
      fun_prop (disch := positivity)
    simpa using this.continuousWithinAt (s := Ioi 0) |>.tendsto
  have y : Tendsto (fun d => (P.best t + d) * Real.exp d) (𝓝[>] 0) (𝓝 (P.best t)) := by
    have : ContinuousAt (fun d => (P.best t + d) * Real.exp d) 0 := by fun_prop
    simpa using this.continuousWithinAt (s := Ioi 0) |>.tendsto
  have d : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨a,ha,hb⟩ := (d.and (x.eventually_const_lt hb)).exists
    filter_upwards [k,tp.eventually (P.eventually_close ha),e a ha] with i k c e
    exact hb.trans_le (h.compare k c ha.le e).1
  · intro b hb
    obtain ⟨a,ha,hb⟩ := (d.and (y.eventually_lt_const hb)).exists
    filter_upwards [k,tp.eventually (P.eventually_close ha),e a ha] with i k c e
    exact (h.compare k c ha.le e).2.trans_lt hb

@[expose] def CutSubadd (P : Price C) (t : C → ℝ) : Prop :=
  ∀ ⦃p X Y Z⦄, P.IsCut p X Y Z → t Y ≤ t X + t Z

lemma cutSubadd_norm {E : Type*} [NormedAddCommGroup E] {A : C → E} (h : IsCharge A) :
    P.CutSubadd (fun X => ‖A X‖) := by
  intro p X Y Z cut
  dsimp only
  rw [h cut.ext]
  exact norm_add_le ..

open scoped Real

/-- To bound a cut-subadditive expense by mass, it suffices to test
objects with charge norm close to mass. -/
lemma Expense.best_le_test (h : P.Expense t) (sub : P.CutSubadd t)
    (ha : 0 ≤ a) (hb : b < 1)
    (test : ∀ X, 0 < P.mass X → b * P.mass X ≤ ‖P.Z X‖ → t X ≤ a * P.mass X) :
    P.best t ≤ a := by
  have tend : Tendsto (fun d : ℝ => Real.cos (π*d)) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun d => Real.cos (π*d)) 0 := by fun_prop
    simpa using this.continuousWithinAt (s := Ioi 0) |>.tendsto
  obtain ⟨d,bd,d₁,d₂⟩ := ((tend.eventually_const_le hb).and
    (show ∀ᶠ d : ℝ in 𝓝[>] 0, d ∈ Ioo 0 (1/2) from Ioo_mem_nhdsGT (by norm_num))).exists
  refine h.best_le ha ?_
  intro X
  induction X using P.toCuts.induction_centered d₁ with
  | small p X i =>
    rcases (P.mass_nonneg X).eq_or_lt with m | m
    · simpa [← m] using h.le X
    refine test X m ((mul_le_mul_of_nonneg_right bd m.le).trans
      ((P.cos_mass_le d₁.le d₂ ⟨P.high_ge i.1, i.2⟩).trans
        ((le_abs_self _).trans (abs_turnRe_le ..))))
  | step p X Y Z cut x z =>
    rw [P.mass_split cut, mul_add]
    exact (sub cut).trans (add_le_add x z)

/-- Hypotenuse, for bonus perturbations. -/
def bonus (a b : ℝ) : ℝ := ‖(⟨a,b⟩ : ℂ)‖

lemma bonus_nonneg (a b : ℝ) : 0 ≤ bonus a b := norm_nonneg _

lemma bonus_sq (a b : ℝ) : bonus a b ^ 2 = a^2 + b^2 := by
  simp [bonus, Complex.sq_norm, Complex.normSq_apply, ← pow_two]

lemma le_bonus (a b : ℝ) : b ≤ bonus a b := Complex.im_le_norm ⟨a,b⟩

lemma bonus_add (a b c d : ℝ) : bonus (a+c) (b+d) ≤ bonus a b + bonus c d :=
  norm_add_le (⟨a,b⟩ : ℂ) (⟨c,d⟩ : ℂ)

lemma bonus_mono {c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ac : a ≤ c) (bd : b ≤ d) :
    bonus a b ≤ bonus c d := by
  refine le_of_sq_le_sq ?_ (bonus_nonneg _ _)
  rw [bonus_sq, bonus_sq]
  gcongr

lemma bonus_lipschitz (a b d : ℝ) : |bonus a b - bonus a d| ≤ |b - d| := by
  apply (abs_norm_sub_norm_le ..).trans
  refine le_of_sq_le_sq ?_ (abs_nonneg _)
  simp [Complex.sq_norm, Complex.normSq_apply, ← pow_two]

lemma bonus_le (ha : 0 ≤ a) (hb : 0 ≤ b) : bonus a b ≤ a + b := by
  refine le_of_sq_le_sq ?_ (add_nonneg ha hb)
  rw [bonus_sq]; linarith [mul_nonneg ha hb]

lemma Expense.withBonus (h : P.Expense t) (k : P.Expense u) :
    P.Expense (fun X => bonus (u X) (t X)) where
  nonneg _ := bonus_nonneg ..
  bound := ⟨P.best u + P.best t, fun X => by
    rw [add_mul]
    exact (bonus_le (k.nonneg X) (h.nonneg X)).trans (add_le_add (k.le X) (h.le X))⟩

lemma Expense.withBonus_low (h : P.Expense t) (k : P.Expense u) :
    P.best t ≤ P.best (fun X => bonus (u X) (t X)) :=
  h.best_le (h.withBonus k).best_nonneg fun X => (le_bonus ..).trans ((h.withBonus k).le X)

lemma Expense.withBonus_high (h : P.Expense t) (k : P.Expense u) :
    P.best (fun X => bonus (u X) (t X)) ≤ P.best t + P.best u :=
  (h.withBonus k).best_le (add_nonneg h.best_nonneg k.best_nonneg) fun X => by
    rw [add_comm, add_mul]
    exact (bonus_le (k.nonneg X) (h.nonneg X)).trans (add_le_add (k.le X) (h.le X))

lemma CutSubadd.withBonus (f : P.CutSubadd t) (g : P.CutSubadd u)
    (h : P.Expense t) (k : P.Expense u) :
    P.CutSubadd (fun X => bonus (u X) (t X)) :=
  fun _ _ _ _ cut => (bonus_mono (k.nonneg _) (h.nonneg _) (g cut) (f cut)).trans (bonus_add ..)

end OAI.NumberTheory.Langlands.Price
