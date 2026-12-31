module

public import OAI.NumberTheory.Langlands.Score.PairLayer
public import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Integrating cut costs

We just need Lovász extensions for Lipschitz degrees here, on integrable flags; use
real arithmetic directly for convenience. Simple bookkeeping of layer integrals.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open MeasureTheory

/-- A ticket to write `x` as the layer integral of cut costs `f`, with baseline `a` at
negative levels. Linear combinations can then be bounded using cut inequalities. -/
def Ticket (x a : ℝ) (f : ℝ → ℝ) : Prop :=
  let g := fun t => f t - if t ≤ 0 then a else 0
  Integrable g ∧ x = ∫ t, g t

namespace Ticket

variable {x a y b : ℝ} {f g : ℝ → ℝ}

lemma le (h : Ticket x a f) (k : Ticket y b g)
    (e : a = b) (cut : ∀ t, f t ≤ g t) : x ≤ y := by
  subst b
  rw [h.2, k.2]
  exact integral_mono h.1 k.1 fun t => sub_le_sub_right (cut t) _

lemma eq (h : Ticket x a f) (k : Ticket y b g)
    (e : a = b) (cut : ∀ t, f t = g t) : x = y := by
  rw [h.2, k.2, e, funext cut]

lemma zero : Ticket 0 0 (fun _ => 0) := by simp [Ticket]

lemma add (h : Ticket x a f) (k : Ticket y b g) :
    Ticket (x + y) (a + b) (fun t => f t + g t) := by
  simp only [Ticket, h.2, k.2,
    show ∀ t, f t + g t - (if t ≤ 0 then a + b else 0) =
      (f t - if t ≤ 0 then a else 0) + (g t - if t ≤ 0 then b else 0)
      from fun t => by split <;> ring]
  exact ⟨h.1.add k.1, (integral_add h.1 k.1).symm⟩

lemma mul (h : Ticket x a f) (c : ℝ) :
    Ticket (c * x) (c * a) (fun t => c * f t) := by
  simp only [Ticket, h.2,
    show ∀ t, c * f t - (if t ≤ 0 then c * a else 0) =
      c * (f t - if t ≤ 0 then a else 0) from fun t => by split <;> ring]
  exact ⟨h.1.const_mul _, (integral_const_mul ..).symm⟩

lemma sum {I : Type*} [Fintype I] {x a : I → ℝ} {f : I → ℝ → ℝ}
    (h : ∀ i, Ticket (x i) (a i) (f i)) :
    Ticket (∑ i, x i) (∑ i, a i) (fun t => ∑ i, f i t) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

end Ticket

variable {L : Type*} [CompleteLattice L]

def collect (d : L → ℝ) (X : Score L) : ℝ :=
  ∫ t, d (X.ge t) - if t ≤ 0 then d ⊤ else 0

variable [Ranked L]

/-- Regular (Lipschitz) degree with constant. -/
structure Regular (d : L → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bot : d ⊥ = 0
  supermod : Supermodular d
  lip (x y : L) : d x - d y ≤ C * rdist x y

namespace Regular

variable {d e : L → ℝ} {C D : ℝ} {X : Score L}

lemma mono (h : Regular d C) (le : C ≤ D) : Regular d D :=
  ⟨h.nonneg.trans le, h.bot, h.supermod, fun x y =>
    (h.lip x y).trans (mul_le_mul_of_nonneg_right le (rdist_nonneg ..))⟩

lemma abs_sub (h : Regular d C) (x y) : |d x - d y| ≤ C * rdist x y := by
  rw [abs_sub_le_iff]
  exact ⟨h.lip x y, rdist_comm y x ▸ h.lip y x⟩

lemma add (h : Regular d C) (k : Regular e D) :
    Regular (fun x => d x + e x) (C + D) := by
  refine ⟨add_nonneg h.nonneg k.nonneg, by rw [h.bot, k.bot, add_zero], fun x y => ?_, ?_⟩
  · linarith only [h.supermod x y, k.supermod x y]
  · exact fun x y => by linarith only [h.lip x y, k.lip x y]

lemma zero : Regular (fun _ : L => 0) 0 :=
  ⟨le_rfl, rfl, fun _ _ => le_rfl, by simp⟩

lemma sum {I : Type*} [Fintype I] {d : I → L → ℝ} {c : I → ℝ}
    (h : ∀ i, Regular (d i) (c i)) :
    Regular (fun x => ∑ i, d i x) (∑ i, c i) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma measurable (h : Regular d C) (X : Score L) :
    Measurable (fun t => d (X.ge t)) := by
  have a : Antitone (fun t => rk (X.ge t)) := fun _ _ le => rk_mono (X.ge_antitone le)
  have b : Antitone (fun t => d (X.ge t) + C * rk (X.ge t)) := by
    intro s t le
    have := h.lip (X.ge t) (X.ge s)
    rw [rdist_of_le (X.ge_antitone le)] at this
    dsimp; linarith only [this]
  simpa using show Measurable (fun t => d (X.ge t) + C * rk (X.ge t) - C * rk (X.ge t)) from
    b.measurable.sub (measurable_const.mul a.measurable)

variable [CutOK L]

lemma flat (a : ℝ) : Regular (fun x : L => a * rk x) |a| := by
  refine ⟨abs_nonneg _, by rw [rk_bot, mul_zero], fun x y => ?_, fun x y => ?_⟩
  · rw [← mul_add, ← mul_add, rk_sup_add_rk_inf]
  · rw [← mul_sub]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_rk_sub_le_rdist ..) (abs_nonneg _)

lemma abs_le (h : Regular d C) (x) : |d x| ≤ C * rk x := by
  simpa only [h.bot, sub_zero, rdist_comm x, rdist_of_le bot_le, rk_bot] using h.abs_sub x ⊥

lemma ticket (h : Regular d C) (hX : X.L1) :
    Ticket (collect d X) (d ⊤) (fun t => d (X.ge t)) := by
  refine ⟨?_, rfl⟩
  apply ((Score.mean_by_layer hX).1.abs.const_mul C).mono'
  · exact ((h.measurable X).sub (Measurable.ite measurableSet_Iic
      measurable_const measurable_const)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    simp only [Real.norm_eq_abs]
    split
    · rw [abs_of_nonpos (sub_nonpos.mpr (rk_mono le_top)), neg_sub, ← rdist_of_le le_top]
      exact h.abs_sub ..
    · rw [sub_zero, sub_zero, abs_of_nonneg (rk_nonneg _)]
      exact h.abs_le _

end Regular

variable [CutOK L] {F X : Score L}

lemma ticket_pair (hF : F.L2) (hX : X.L2) :
    Ticket (F.pair X) (F.mean) (fun t => F.pair (.ind (X.ge t))) :=
  hF.pair_by_layer hX

lemma ticket_mean (hX : X.L1) :
    Ticket X.mean (rk (⊤ : L)) (fun t => rk (X.ge t)) :=
  Score.mean_by_layer hX

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- View as degree on the ranked lattice (junk if no such degree). -/
def asDegree (d : L → ℝ) : Degree L :=
  open Classical in
    if h : ∃ D : Degree L, ∀ x, D x = ↑(d x) then h.choose else 0

def slope (d : L → ℝ) : Score L :=
  (asDegree d).hn

namespace Regular

variable [CutOK L] {d : L → ℝ} {a b C : ℝ}

lemma asDegree_apply (h : Regular d C) (x : L) : asDegree d x = ↑(d x) := by
  suffices e : ∃ D : Degree L, ∀ x, D x = ↑(d x) by
    rw [asDegree, dite_eq_left e]
    exact e.choose_spec _
  let := Ranked.metricSpace L
  have hl : LipschitzWith ⟨C,h.nonneg⟩ d := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq]; exact h.abs_sub x y
  exact ⟨{
    toFun := fun x => d x
    bot := by rw [h.bot]; rfl
    top_ne_bot := EReal.coe_ne_bot _
    bounded := ⟨C * rk (⊤ : L), fun x =>
      EReal.coe_le_coe_iff.mpr (((le_abs_self _).trans (h.abs_le x)).trans
        (mul_le_mul_of_nonneg_left (rk_mono le_top) h.nonneg))⟩
    supermod := fun x y => by dsimp only; exact_mod_cast h.supermod x y
    usc := (continuous_coe_real_ereal.comp hl.continuous).upperSemicontinuous
  }, fun _ => rfl⟩

lemma le_profit (h : Regular d C) (t : ℝ) (x : L) :
    d x - t * rk x ≤ (asDegree d).profit t := by
  have := (asDegree d).net_le_profit t x
  rwa [Degree.net, h.asDegree_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff] at this

lemma profit_eq (h : Regular d C) (t : ℝ) :
    (asDegree d).profit t = d ((slope d).ge t) - t * rk ((slope d).ge t) := by
  have := ((asDegree d).net_hn_ge t).symm
  rw [Degree.net, h.asDegree_apply, ← EReal.coe_sub] at this
  exact EReal.coe_injective this

lemma optimal (h : Regular d C) (t : ℝ) (x : L) :
    d x - t * rk x ≤ d ((slope d).ge t) - t * rk ((slope d).ge t) :=
  (h.profit_eq t) ▸ h.le_profit t x

lemma isOpt (h : Regular d C) {x : L} {t : ℝ}
    (hx : ∀ y, d y - t * rk y ≤ d x - t * rk x) :
    (asDegree d).IsOpt t x := by
  rw [Degree.isOpt_iff, h.asDegree_apply, EReal.coe_le_coe_iff, h.profit_eq, ← le_sub_iff_add_le]
  exact hx _

lemma inRange (h : Regular d C)
    (lo : ∀ x, d x - d ⊤ ≤ -a * (rk (⊤ : L) - rk x))
    (hi : ∀ x, d x ≤ b * rk x) : (slope d).InRange a b := by
  rw [Score.InRange, ← Score.ge_eq_top, ← Score.gt_eq_bot]

  constructor
  · exact top_unique (h.isOpt fun x => by linarith only [lo x]).le_hn_ge
  · exact bot_unique (h.isOpt fun x => by rw [h.bot,rk_bot]; linarith only [hi x]).hn_gt_le

lemma range (h : Regular d C) : (slope d).InRange (-C) C :=
  h.inRange (fun x => by rw [neg_neg, ← rdist_of_le le_top]; exact h.lip ..)
    (fun x => (le_abs_self _).trans (h.abs_le x))

lemma bounded (h : Regular d C) : (slope d).Bounded :=
  ⟨_, _, h.range⟩

end Regular

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
