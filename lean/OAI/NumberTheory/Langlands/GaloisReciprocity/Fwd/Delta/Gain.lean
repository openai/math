module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Maximum
import Mathlib.Tactic.LinearCombination

/-!
# Gain optimizers

Lipschitz supermodular `Gain` on a complete normalized ranked lattice;
greatest optimizer `opt` on an interval; decomposition `Gain.opt_sup`
if the gain adds on a direct sum.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta

variable {L : Type*} [CompleteLattice L]

/-- Monotone Lipschitz supermodular function (zero at bottom). -/
structure Gain [Ranked L] (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  lip : ∃ C ≥ 0, ∀ x y, f x ≤ f y + C * gap x y
  supermod (x y) : f x + f y ≤ f (x ⊔ y) + f (x ⊓ y)

/-- Additivity on a pair. -/
def Split (f : L → ℝ) (x y : L) : Prop :=
  f (x ⊔ y) = f x + f y

theorem Split.symm {f : L → ℝ} {x y : L} (h : Split f x y) : Split f y x := by
  rw [Split, sup_comm, h, add_comm]

variable [Ranked L]

/-- Objective net of rank charge. -/
def net (f : L → ℝ) (t : ℝ) (x : L) : ℝ :=
  f x - t * rk x

/-- Greatest net optimizer on interval `[i,j]`, rate `t`. -/
def opt (f : L → ℝ) (i j : L) (t : ℝ) : L :=
  sSup {x | x ∈ Set.Icc i j ∧ ∀ y ∈ Set.Icc i j, net f t y ≤ net f t x}

namespace Gain

variable {f g : L → ℝ} {a b x y i j : L}

theorem zero : Gain (fun _ : L => 0) where
  bot := rfl
  lip := ⟨0, le_rfl, fun _ _ => by rw [zero_mul, add_zero]⟩
  supermod _ _ := le_rfl

theorem add (hf : Gain f) (hg : Gain g) : Gain (fun x => f x + g x) where
  bot := by rw [hf.bot, hg.bot, add_zero]
  lip := by
    obtain ⟨C, hC, hC'⟩ := hf.lip
    obtain ⟨D, hD, hD'⟩ := hg.lip
    refine ⟨C + D, add_nonneg hC hD, fun x y => ?_⟩
    linear_combination hC' x y + hD' x y
  supermod x y := by linear_combination hf.supermod x y + hg.supermod x y

theorem mul (hf : Gain f) {c : ℝ} (hc : 0 ≤ c) : Gain (fun x => c * f x) where
  bot := by rw [hf.bot, mul_zero]
  lip := by
    obtain ⟨C, hC, hC'⟩ := hf.lip
    refine ⟨c * C, mul_nonneg hc hC, fun x y => ?_⟩
    rw [mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hC' x y) hc
  supermod x y := by
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hf.supermod x y) hc

theorem sum {ι : Type*} {s : Finset ι} {F : ι → L → ℝ}
    (h : ∀ i ∈ s, Gain (F i)) : Gain (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact zero
  | @insert _ _ hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h _ (Finset.mem_insert_self ..)).add
        (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

variable (hf : Gain f)
include hf

theorem mono : Monotone f := by
  obtain ⟨C, -, hC⟩ := hf.lip
  intro x y hxy
  simpa only [gap_eq_zero.mpr hxy, mul_zero, add_zero] using hC x y

theorem continuous [MetricSpace L] [RankMetric L] : Continuous f := by
  obtain ⟨C, hC, hC'⟩ := hf.lip
  suffices LipschitzWith ⟨C, hC⟩ f from this.continuous
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have step (x y) : f x - f y ≤ C * rdist x y :=
    (sub_le_iff_le_add'.mpr (hC' x y)).trans
      (mul_le_mul_of_nonneg_left (gap_le_rdist x y) hC)
  rw [Real.dist_eq, dist_eq_rdist, abs_sub_le_iff]
  exact ⟨step x y, rdist_comm y x ▸ step y x⟩

theorem net_supermod (t : ℝ) (x y : L) :
    net f t x + net f t y ≤ net f t (x ⊔ y) + net f t (x ⊓ y) := by
  unfold net
  linear_combination hf.supermod x y + t * rk_sup_add_rk_inf x y

attribute [local instance] RankMetric.orderClosedTopology

/-- Greatest optimizer properties. -/
theorem opt_spec [CutOK L] (h : i ≤ j) (t : ℝ) :
    opt f i j t ∈ Set.Icc i j ∧
    (∀ x ∈ Set.Icc i j, net f t x ≤ net f t (opt f i j t)) ∧
    (∀ x ∈ Set.Icc i j, net f t (opt f i j t) ≤ net f t x → x ≤ opt f i j t) := by
  let := Ranked.metricSpace L
  have hc : Continuous (net f t) :=
    hf.continuous.sub (continuous_const.mul continuous_rk)
  obtain ⟨m, hm, hmax, hgreat⟩ := exists_maximum (s := Set.Icc i j)
    ⟨i, le_rfl, h⟩
    (fun _ => isClosed_Icc.inter (isClosed_le continuous_const hc))
    (fun _ hx _ hy => ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩)
    (fun _ hx _ hy => ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩)
    (fun _ _ _ _ => hf.net_supermod t _ _)
  have hop : opt f i j t = m :=
    le_antisymm
      (sSup_le fun x hx => hgreat x hx.1 (hx.2 m hm))
      (le_sSup ⟨hm, hmax⟩)
  rw [hop]
  exact ⟨hm, hmax, hgreat⟩

theorem opt_mem [CutOK L] (h : i ≤ j) (t : ℝ) : opt f i j t ∈ Set.Icc i j :=
  (hf.opt_spec h t).1

theorem net_le_opt [CutOK L] (hx : x ∈ Set.Icc i j) (t : ℝ) :
    net f t x ≤ net f t (opt f i j t) :=
  (hf.opt_spec (hx.1.trans hx.2) t).2.1 x hx

theorem le_opt [CutOK L] (hx : x ∈ Set.Icc i j) {t : ℝ}
    (h : net f t (opt f i j t) ≤ net f t x) : x ≤ opt f i j t :=
  (hf.opt_spec (hx.1.trans hx.2) t).2.2 x hx h

theorem opt_mono [CutOK L] {i' j' : L} (h : i ≤ j) (h' : i' ≤ j') (hi : i ≤ i')
    (hj : j ≤ j') {t t' : ℝ} (ht : t' ≤ t) : opt f i j t ≤ opt f i' j' t' := by
  let x := opt f i j t
  let y := opt f i' j' t'
  have hx : x ∈ Set.Icc i j := hf.opt_mem h t
  have hy : y ∈ Set.Icc i' j' := hf.opt_mem h' t'
  have h₁ : net f t (x ⊓ y) ≤ net f t x :=
    hf.net_le_opt ⟨le_inf hx.1 (hi.trans hy.1), inf_le_left.trans hx.2⟩ _
  have h₂ : net f t' y ≤ net f t' (x ⊔ y) := by
    have h₃ := hf.net_supermod t' x y
    unfold net at h₁ h₃ ⊢
    linear_combination h₁ + h₃ + mul_nonneg (sub_nonneg.mpr ht) (show
      0 ≤ rk x - rk (x ⊓ y) from gap_nonneg x y)
  exact le_sup_left.trans (hf.le_opt
    ⟨hy.1.trans le_sup_right, sup_le (hx.2.trans hj) hy.2⟩ h₂)

private theorem split_left (hd : Disjoint a b) (hs : Split f a b) (hx : x ≤ a) :
    Split f x b := by
  have hd' : Disjoint x b := hd.mono_left hx
  apply le_antisymm
  · have h := hf.supermod (x ⊔ b) a
    rw [sup_inf_assoc_of_le b hx, hd.symm.eq_bot, sup_bot_eq,
      show x ⊔ b ⊔ a = a ⊔ b by
        rw [sup_comm _ a, ← sup_assoc, sup_eq_left.mpr hx], hs] at h
    linear_combination h
  · simpa only [hd'.eq_bot, hf.bot, add_zero] using hf.supermod x b

/-- Additivity on a direct sum passes to subpairs. -/
theorem split_mono (hd : Disjoint a b) (hs : Split f a b) (hx : x ≤ a) (hy : y ≤ b) :
    Split f x y :=
  Split.symm (hf.split_left (hd.mono_left hx).symm (Split.symm (hf.split_left hd hs hx)) hy)

theorem net_split [CutOK L] (hd : Disjoint a b) (hs : Split f a b)
    (hx : x ≤ a) (hy : y ≤ b) (t : ℝ) : Split (net f t) x y := by
  have r := rk_sup_add_rk_inf x y
  rw [(hd.mono hx hy).eq_bot, rk_bot, add_zero] at r
  rw [Split, net, net, net, hf.split_mono hd hs hx hy, r, mul_add]
  abel

/-- Greatest optimizer splits on an additive direct sum. Here `a,b`
are the upper endpoints; use `split_mono` if the given splitting is
higher up. -/
theorem opt_sup [CutOK L] (hd : Disjoint a b) (hs : Split f a b)
    (hi : i ≤ a) (hj : j ≤ b) (t : ℝ) :
    opt f (i ⊔ j) (a ⊔ b) t = opt f i a t ⊔ opt f j b t := by
  let x := opt f (i ⊔ j) (a ⊔ b) t
  let u := opt f i a t
  let v := opt f j b t
  let p := b ⊓ (a ⊔ x)
  change x = u ⊔ v
  have hij := sup_le_sup hi hj
  have hx := hf.opt_mem hij t
  have hu := hf.opt_mem hi t
  have hv := hf.opt_mem hj t
  have huv : u ⊔ v ≤ x := sup_le
    (hf.opt_mono hi hij le_sup_left le_sup_left le_rfl)
    (hf.opt_mono hj hij le_sup_right le_sup_right le_rfl)
  have hp : p ∈ Set.Icc j b :=
    ⟨le_inf hj (le_sup_right.trans (hx.1.trans le_sup_right)), inf_le_left⟩
  have ha : a ⊓ x ∈ Set.Icc i a :=
    ⟨le_inf hi (le_sup_left.trans hx.1), inf_le_left⟩
  have hproj : a ⊔ p = a ⊔ x := by
    dsimp only [p]
    rw [← sup_inf_assoc_of_le b le_sup_left]
    exact inf_eq_right.mpr (sup_le le_sup_left hx.2)
  -- Objective bounded by that of meet and projection.
  have h₁ : net f t u + net f t v ≤ net f t (a ⊓ x) + net f t p := by
    rw [← hf.net_split hd hs hu.2 hv.2]
    refine (hf.net_le_opt ⟨sup_le_sup hu.1 hv.1, sup_le_sup hu.2 hv.2⟩ t).trans ?_
    have h := hf.net_supermod t a x
    rw [← hproj, hf.net_split hd hs le_rfl hp.2] at h
    linear_combination h
  have ha' : a ⊓ x ≤ u := by
    apply hf.le_opt ha
    linear_combination h₁ + hf.net_le_opt hp t
  have hp' : p ≤ v := by
    apply hf.le_opt hp
    linear_combination h₁ + hf.net_le_opt ha t
  -- Projection therefore inside, giving decomposition.
  have hpx : p ≤ x := hp'.trans (le_sup_right.trans huv)
  have heq : p ⊔ a ⊓ x = x := by
    rw [← sup_inf_assoc_of_le a hpx, sup_comm p, hproj, inf_eq_right.mpr le_sup_right]
  exact le_antisymm (heq ▸ sup_le (hp'.trans le_sup_right) (ha'.trans le_sup_left)) huv

theorem opt_sup_inf [CutOK L] (hd : Disjoint a b) (hs : Split f a b)
    (hi : i ≤ a) (hj : j ≤ b) (t : ℝ) :
    opt f (i ⊔ j) (a ⊔ b) t ⊓ a = opt f i a t := by
  rw [hf.opt_sup hd hs hi hj,
    sup_inf_assoc_of_le _ (hf.opt_mem hi t).2,
    (hd.symm.mono_left (hf.opt_mem hj t).2).eq_bot, sup_bot_eq]

end Gain

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta
