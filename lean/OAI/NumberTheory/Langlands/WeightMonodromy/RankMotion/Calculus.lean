module

public import Mathlib.Algebra.Order.Pi
public import OAI.NumberTheory.Langlands.FinLaw.Pi
public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Witness
import Mathlib.Tactic.Linarith

/-!
# Multilinear estimates for rank motion

Key lemma: the Witness box oscillation bound.
-/

@[expose] public section

noncomputable section

/-!
## Multilinear calculus on site assignments

Independent subprobabilities at each site (remaining probability abstains).
Increment bounds with the gradients on a box. Everything elementary via
telescoping over coordinates.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

open Finset
open scoped Classical

variable {I G : Type*}

/-- Tuple of site laws, or independent product on partial assignments. -/
abbrev Trial (I G : Type*) := I → FinLaw (Option G)

/-- The site probabilities excluding abstention. -/
def wt (A : Trial I G) : I → G → ℝ := fun i g => A i (some g)

variable [Fintype I]

/-- Multilinear extension. -/
def mean (f : Stat I G) (A : Trial I G) : ℝ :=
  (FinLaw.pi A).expect f

/-- Gradient, in coordinates `wt`. -/
def grad (f : Stat I G) (A : Trial I G) (i : I) (g : G) : ℝ :=
  (FinLaw.pi A).expect fun s => diff f s i g

theorem Submod.grad_nonneg {f : Stat I G} (hf : Submod f) (A) : 0 ≤ grad f A :=
  fun i g => (FinLaw.pi A).expect_nonneg fun _ _ => hf.nonneg _ i g

variable [Fintype G]

def dot (u v : I → G → ℝ) : ℝ := ∑ i, ∑ g, u i g * v i g

theorem dot_mono {u v w : I → G → ℝ} (hu : 0 ≤ u) (h : v ≤ w) :
    dot u v ≤ dot u w :=
  sum_le_sum fun i _ => sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h i g) (hu i g)

theorem dot_sub (u v w : I → G → ℝ) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

omit [Fintype I] in
private theorem exp_center (m : FinLaw (Option G)) (f : Option G → ℝ) :
    m.expect f - f none = ∑ g, m (some g) * (f (some g) - f none) := by
  have : m.expect (fun g => f g - f none) = m.expect f - f none := by
    rw [m.expect_sub, m.expect_const]
  rw [← this, m.expect_univ, Fintype.sum_option, sub_self, mul_zero, zero_add]

theorem mean_update (f : Stat I G) (A : Trial I G) (i m) :
    mean f (Function.update A i m) - mean f A =
      ∑ g, (m (some g) - wt A i g) * grad f A i g := by
  unfold mean grad
  have h := FinLaw.expect_update_pi A i (A i) f
  rw [Function.update_eq_self] at h
  rw [FinLaw.expect_update_pi, h, ← FinLaw.expect_sub]
  simp only [← FinLaw.expect_const_mul, ← FinLaw.expect_sum]
  apply FinLaw.expect_congr
  intro s _
  rw [← sub_sub_sub_cancel_right _ _ (f (Function.update s i none)),
    exp_center m (fun g => f (Function.update s i g)),
    exp_center (A i) (fun g => f (Function.update s i g)),
    ← sum_sub_distrib]
  refine sum_congr rfl fun _ _ => ?_
  rw [sub_mul]
  rfl

private theorem telescope (f : Stat I G) {A B : Trial I G} (h : wt A ≤ wt B) :
    ∃ C : I → Trial I G, (∀ i, wt (C i) ∈ Set.Icc (wt A) (wt B)) ∧
      mean f B - mean f A = dot (wt B - wt A) (fun i => grad f (C i) i) := by
  let P (a : Finset I) : Trial I G := fun i => if i ∈ a then B i else A i
  have hp a : wt (P a) ∈ Set.Icc (wt A) (wt B) := by
    constructor
    · intro i g
      unfold wt
      dsimp only [P]
      split
      · exact h i g
      · exact le_rfl
    · intro i g
      unfold wt
      dsimp only [P]
      split
      · exact le_rfl
      · exact h i g
  suffices ∀ a, ∃ C : I → Trial I G, (∀ i, wt (C i) ∈ Set.Icc (wt A) (wt B)) ∧
      mean f (P a) - mean f A =
        ∑ i ∈ a, ∑ g, (wt B i g - wt A i g) * grad f (C i) i g by
    have hu : P univ = B := funext fun _ => ite_eq_left (mem_univ _)
    specialize this univ
    rw [hu] at this
    exact this
  intro a
  induction a using Finset.induction_on with
  | empty =>
    refine ⟨_, fun _ => hp ∅, ?_⟩
    rw [show P ∅ = A from funext fun _ => ite_eq_right (notMem_empty _), sub_self, sum_empty]
  | insert i a hi ih =>
    obtain ⟨C, hc, he⟩ := ih
    have hu : P (insert i a) = Function.update (P a) i (B i) := by
      funext j
      by_cases hji : j = i
      · subst j
        rw [Function.update_self]
        exact ite_eq_left (mem_insert_self ..)
      · rw [Function.update_of_ne hji]
        simp only [P, mem_insert, hji, false_or]
    have hw : wt (P a) i = wt A i := by
      funext g
      rw [wt, wt, show P a i = A i from ite_eq_right hi]
    refine ⟨Function.update C i (P a), ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst j
        rw [Function.update_self]
        exact hp a
      · rw [Function.update_of_ne hji]
        exact hc j
    rw [hu, ← sub_add_sub_cancel _ (mean f (P a)), mean_update, he, sum_insert hi,
      Function.update_self, hw]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

variable {f : Stat I G} {A B L U : Trial I G}

theorem mean_mono (h : ∀ s i g, 0 ≤ diff f s i g) (hab : wt A ≤ wt B) :
    mean f A ≤ mean f B := by
  obtain ⟨C, _, he⟩ := telescope f hab
  rw [← sub_nonneg, he]
  refine sum_nonneg fun i _ => sum_nonneg fun g _ =>
    mul_nonneg (sub_nonneg.mpr (hab i g)) ?_
  exact (FinLaw.pi (C i)).expect_nonneg fun s _ => h s i g

theorem mean_anti (h : ∀ s i g, diff f s i g ≤ 0) (hab : wt A ≤ wt B) :
    mean f B ≤ mean f A := by
  obtain ⟨C, _, he⟩ := telescope f hab
  rw [← sub_nonpos, he]
  refine sum_nonpos fun i _ => sum_nonpos fun g _ =>
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hab i g)) ?_
  exact (FinLaw.pi (C i)).expect_le fun s _ => h s i g

theorem Submod.grad_anti (hf : Submod f) (hab : wt A ≤ wt B) :
    grad f B ≤ grad f A := by
  intro i g
  apply mean_anti (f := fun s => diff f s i g) _ hab
  intro s j h
  apply sub_nonpos.mpr
  apply hf.anti
  intro k
  by_cases he : k = j
  · subst k
    exact Or.inl (Function.update_self ..)
  · rw [Function.update_of_ne he, Function.update_of_ne he]
    exact Or.inr rfl

theorem Submod.lower (hf : Submod f) (hab : wt A ≤ wt B) (hbu : wt B ≤ wt U) :
    dot (wt B - wt A) (grad f U) ≤ mean f B - mean f A := by
  obtain ⟨C, hc, he⟩ := telescope f hab
  rw [he]
  exact dot_mono (sub_nonneg.mpr hab) fun i => hf.grad_anti ((hc i).2.trans hbu) i

theorem Submod.upper (hf : Submod f) (hla : wt L ≤ wt A) (hab : wt A ≤ wt B) :
    mean f B - mean f A ≤ dot (wt B - wt A) (grad f L) := by
  obtain ⟨C, hc, he⟩ := telescope f hab
  rw [he]
  exact dot_mono (sub_nonneg.mpr hab) fun i => hf.grad_anti (hla.trans (hc i).1) i

theorem mean_nonneg (h : ∀ s i g, 0 ≤ diff f s i g)
    (h0 : 0 ≤ f (fun _ => none)) (A) : 0 ≤ mean f A := by
  let O : Trial I G := fun _ => FinLaw.single none
  have hw : wt O ≤ wt A := by
    intro i g
    simp only [wt, O, FinLaw.single_apply, reduceCtorEq, ↓reduceIte]
    exact (A i).nonneg _
  apply le_trans _ (mean_mono h hw)
  apply (FinLaw.pi O).expect_nonneg
  intro s hs
  rw [FinLaw.mem_support_pi] at hs
  have he : s = fun _ => none := funext fun i => by
    simpa only [O, FinLaw.support_single, mem_singleton] using hs i
  exact he ▸ h0

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

/-!
## Box estimate

For a sitewise mixture of laws using the given shares, compare the global
and local values. Their discrepancy has small oscillation on a box: either
the error potential increases or the global gradient drops across the box.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Witness

open Finset
open scoped Classical

variable {I G J : Type*} [Fintype I] [Fintype J] [AddGroup G]
  {B E : ℝ} {p : I → J → ℝ} {t : (I → G) → ℝ}
  (W : Witness B E p t)

def pot : Stat I G := fun s => (∑ j, W.d j s) + 2 * W.e s - 3 * W.r s

theorem mean_pot (A : Trial I G) :
    mean W.pot A = (∑ j, mean (W.d j) A) + 2 * mean W.e A - 3 * mean W.r A := by
  unfold pot
  simp only [mean, FinLaw.expect_sub, FinLaw.expect_add, FinLaw.expect_const_mul,
    FinLaw.expect_sum]

theorem pot_le (A) : mean W.pot A ≤ E := by
  apply FinLaw.expect_le
  intro s _
  unfold pot
  exact sub_le_iff_le_add'.mpr (W.small s)

theorem grad_cone (A : Trial I G) (i g) :
    Cone (p i) (grad W.r A i g)
      (fun j => grad (W.d j) A i g) (grad W.e A i g) := by
  intro c hc w hw
  simp only [grad, ← FinLaw.expect_const_mul, ← FinLaw.expect_sum, ← FinLaw.expect_add]
  exact FinLaw.expect_mono _ (fun s _ => W.compare s i g c hc w hw)

variable [Fintype G]

theorem pot_nonneg (hp : ∀ i, ∑ j, p i j = 1) (A) : 0 ≤ mean W.pot A := by
  apply mean_nonneg
  · intro s i g
    have h := W.compare s i g 1 zero_le_one (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
    have k := W.compare s i g 1 zero_le_one (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
    simp only [diff, mul_one, hp, one_mul, sum_sub_distrib] at h
    simp only [diff, mul_zero, zero_mul, sum_const_zero] at k
    unfold diff pot
    linarith only [h, k]
  · simp only [pot, fun j => (W.sd j).init, W.se.init, W.sr.init, sum_const_zero, mul_zero,
      add_zero, sub_zero, le_refl]

/-- Gradient drop over the box. -/
def drop (L U : Trial I G) : ℝ :=
  dot (wt U - wt L) (grad W.r L - grad W.r U)

variable {L U A₀ A₁ : Trial I G} {P₀ P₁ : J → Trial I G}

private theorem upper_drop
    (hl : wt L ≤ wt A₀) (ha : wt A₀ ≤ wt A₁) (hu : wt A₁ ≤ wt U) :
    mean W.r A₁ - mean W.r A₀ ≤ dot (wt A₁ - wt A₀) (grad W.r U) + W.drop L U := by
  apply (W.sr.upper hl ha).trans
  rw [← sub_le_iff_le_add', ← dot_sub]
  have hn := W.sr.grad_anti (hl.trans (ha.trans hu))
  exact sum_le_sum fun i _ => sum_le_sum fun g _ =>
    mul_le_mul_of_nonneg_right (sub_le_sub (hu i g) (hl i g)) (sub_nonneg.mpr (hn i g))

private theorem compare_dot {w c : I → G → ℝ} {w' : J → I → G → ℝ}
    (hc : 0 ≤ c) (hw : ∀ j, w' j ∈ Set.Icc 0 c)
    (hm : ∀ i g, w i g = ∑ j, p i j * w' j i g) (U : Trial I G) :
    dot w (grad W.r U) + dot c (grad W.r U) ≤
      (∑ j, dot (w' j) (grad (W.d j) U)) + dot c (grad W.e U) := by
  unfold dot
  conv_rhs => rw [sum_comm]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  conv_rhs => rw [sum_comm]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro g _
  rw [← add_mul, hm]
  exact W.grad_cone U i g _ (hc i g) (fun j => w' j i g)
    (fun j => ⟨(hw j).1 i g, (hw j).2 i g⟩)

structure Mix (p : I → J → ℝ) (L U A : Trial I G) (P : J → Trial I G) : Prop where
  bounds : wt A ∈ Set.Icc (wt L) (wt U)
  inside : ∀ j, wt (P j) ∈ Set.Icc (wt L) (wt U)
  avg : ∀ i g, wt A i g = ∑ j, p i j * wt (P j) i g

omit [Fintype I] [AddGroup G] [Fintype G] in
theorem mix_const (hp : ∀ i, ∑ j, p i j = 1)
    (h : wt A₀ ∈ Set.Icc (wt L) (wt U)) :
    Mix p L U A₀ (fun _ => A₀) :=
  ⟨h, fun _ => h, fun _ _ => by rw [← sum_mul, hp, one_mul]⟩

theorem increment
    (h₀ : Mix p L U A₀ P₀) (h₁ : Mix p L U A₁ P₁)
    (ha : wt A₀ ≤ wt A₁) (hp : ∀ j, wt (P₀ j) ≤ wt (P₁ j)) :
    mean W.r A₁ - mean W.r A₀ + (mean W.r U - mean W.r L) ≤
      (∑ j, (mean (W.d j) (P₁ j) - mean (W.d j) (P₀ j))) +
      (mean W.e U - mean W.e L) + 2 * W.drop L U := by
  have hlu := h₀.bounds.1.trans h₀.bounds.2
  apply (add_le_add (W.upper_drop h₀.bounds.1 ha h₁.bounds.2)
    (W.upper_drop le_rfl hlu le_rfl)).trans
  rw [add_add_add_comm, ← two_mul]
  refine add_le_add ?_ le_rfl
  apply le_trans _ (add_le_add
    (sum_le_sum fun j _ => (W.sd j).lower (hp j) (h₁.inside j).2)
    (W.se.lower hlu le_rfl))
  apply W.compare_dot (sub_nonneg.mpr hlu)
  · exact fun j => ⟨sub_nonneg.mpr (hp j), sub_le_sub (h₁.inside j).2 (h₀.inside j).1⟩
  · intro i g
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, ← h₀.avg, ← h₁.avg]

private theorem oscillation'
    (hp : ∀ i, ∑ j, p i j = 1)
    (h₀ : Mix p L U A₀ P₀) (h₁ : Mix p L U A₁ P₁)
    (he : ∀ j, mean (W.d j) (P₀ j) = mean (W.d j) (P₁ j)) :
    mean W.r A₁ - mean W.r A₀ ≤ mean W.pot U - mean W.pot L + 4 * W.drop L U := by
  have hlu := h₀.bounds.1.trans h₀.bounds.2
  have h := W.increment h₀ (mix_const hp ⟨hlu, le_rfl⟩)
    h₀.bounds.2 (fun j => (h₀.inside j).2)
  have k := W.increment (mix_const hp ⟨le_rfl, hlu⟩) h₁
    h₁.bounds.1 (fun j => (h₁.inside j).1)
  simp only [he, sum_sub_distrib] at h
  rw [sum_sub_distrib] at k
  rw [W.mean_pot, W.mean_pot]
  linarith only [h, k]

/-- Box oscillation when the local values stay fixed. -/
theorem oscillation
    (hp : ∀ i, ∑ j, p i j = 1)
    (h₀ : Mix p L U A₀ P₀) (h₁ : Mix p L U A₁ P₁)
    (he : ∀ j, mean (W.d j) (P₀ j) = mean (W.d j) (P₁ j)) :
    |mean W.r A₁ - mean W.r A₀| ≤ mean W.pot U - mean W.pot L + 4 * W.drop L U :=
  abs_sub_le_iff.mpr ⟨W.oscillation' hp h₀ h₁ he,
    W.oscillation' hp h₁ h₀ (fun j => (he j).symm)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Witness

/-!
## Retention

Feed full laws to a trial with given retention fraction. Effect on rank of
retention or conditioning with a small tail.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

open Finset
open scoped Classical

variable {I G J : Type*} [Fintype G]

def retainMass (x : ℝ) (σ : FinLaw G) (g : Option G) : ℝ :=
  g.elim (1 - x) (fun g => x * σ g)

def retainLaw (x : ℝ) (σ : FinLaw G) : FinLaw (Option G) :=
  if hx : x ∈ Set.Icc (0 : ℝ) 1 then
    FinLaw.ofFintype (retainMass x σ)
      (by
        intro g
        cases g with
        | none => exact sub_nonneg.mpr hx.2
        | some g => exact mul_nonneg hx.1 (σ.nonneg g))
      (by
        simp only [Fintype.sum_option, retainMass, Option.elim_none, Option.elim_some,
          ← mul_sum, σ.sum_one_univ, mul_one, sub_add_cancel])
  else FinLaw.single none

def retain (x : ℝ) (σ : I → FinLaw G) : Trial I G := fun i => retainLaw x (σ i)

variable {x y : ℝ}

theorem retain_some (hx : x ∈ Set.Icc (0 : ℝ) 1) (σ : FinLaw G) (g : G) :
    retainLaw x σ (some g) = x * σ g := by
  rw [retainLaw, dite_eq_left hx]
  rfl

theorem wt_retain (hx : x ∈ Set.Icc (0 : ℝ) 1) (σ : I → FinLaw G) (i : I) (g : G) :
    wt (retain x σ) i g = x * (σ i) g :=
  retain_some hx (σ i) g

theorem sum_wt_retain (hx : x ∈ Set.Icc (0 : ℝ) 1) (σ : I → FinLaw G) (i : I) :
    ∑ g, wt (retain x σ) i g = x := by
  simp only [wt_retain hx, ← mul_sum, FinLaw.sum_one_univ, mul_one]

theorem retain_mono (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y)
    (σ : I → FinLaw G) : wt (retain x σ) ≤ wt (retain y σ) := by
  intro i g
  rw [wt_retain ⟨hx, hxy.trans hy⟩, wt_retain ⟨hx.trans hxy, hy⟩]
  exact mul_le_mul_of_nonneg_right hxy ((σ i).nonneg g)

theorem law_ext {μ ν : FinLaw (Option G)} (h : ∀ g, μ (some g) = ν (some g)) : μ = ν := by
  apply FinLaw.ext
  intro g
  cases g with
  | some g => exact h g
  | none =>
    have := μ.sum_one_univ.trans ν.sum_one_univ.symm
    rw [Fintype.sum_option, Fintype.sum_option, sum_congr rfl (fun g _ => h g)] at this
    exact add_right_cancel this

theorem retain_one (σ : I → FinLaw G) :
    retain 1 σ = fun i => (σ i).map some := by
  funext i
  apply law_ext
  intro g
  rw [retain, retain_some ⟨zero_le_one, le_rfl⟩, one_mul,
    FinLaw.map_apply_of_injective _ _ (Option.some_injective _)]

theorem retain_map (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (σ : FinLaw G) {f : G → G} (hf : Function.Bijective f) :
    retainLaw x (σ.map f) = (retainLaw x σ).map (Option.map f) := by
  refine law_ext fun g => ?_
  obtain ⟨g, rfl⟩ := hf.surjective g
  rw [retain_some hx, FinLaw.map_apply_of_injective _ _ hf.injective,
    ← Option.map_some (f := f)]
  rw [FinLaw.map_apply_of_injective _ _ (Option.map_injective hf.injective), retain_some hx]

namespace Witness

variable [Fintype I] [Fintype J] [AddGroup G]
  {B E : ℝ} {p : I → J → ℝ} {t : (I → G) → ℝ}
  (W : Witness B E p t)

include W in
omit [Fintype G] in
theorem total_nonneg : 0 ≤ B :=
  (sum_nonneg fun i _ => W.cap_nonneg i).trans W.total

omit [Fintype G] in
theorem grad_cap (A) (i g) : grad W.r A i g ≤ W.cap i :=
  (FinLaw.pi A).expect_le fun s _ => W.limit s i g

theorem dot_le {u : I → G → ℝ} (hu : 0 ≤ u) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ i, ∑ g, u i g = c) (A) :
    dot u (grad W.r A) ≤ c * B := by
  apply le_trans _ (mul_le_mul_of_nonneg_left W.total hc)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← hs i, sum_mul]
  exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (W.grad_cap A i g) (hu i g)

theorem retain_upper {σ τ : I → FinLaw G} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (h : wt (retain x σ) ≤ wt (retain 1 τ)) :
    mean W.r (retain 1 τ) - mean W.r (retain x σ) ∈ Set.Icc 0 ((1 - x) * B) := by
  refine ⟨sub_nonneg.mpr (mean_mono W.sr.nonneg h), (W.sr.upper le_rfl h).trans ?_⟩
  apply W.dot_le (sub_nonneg.mpr h) (sub_nonneg.mpr hx.2)
  intro i
  simp only [Pi.sub_apply, sum_sub_distrib, sum_wt_retain hx,
    sum_wt_retain ⟨zero_le_one, le_rfl⟩]

theorem retain_error (hx : x ∈ Set.Icc (0 : ℝ) 1) (σ : I → FinLaw G) :
    |mean W.r (retain 1 σ) - mean W.r (retain x σ)| ≤ (1 - x) * B := by
  obtain ⟨h, h'⟩ := W.retain_upper hx (retain_mono hx.1 le_rfl hx.2 σ)
  exact (abs_of_nonneg h).trans_le h'

theorem condition_error {τ : ℝ} {σ good : I → FinLaw G}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i g, (1 - τ) * good i g ≤ σ i g) :
    |mean W.r (retain 1 good) - mean W.r (retain 1 σ)| ≤ τ * B := by
  have hx : 1 - τ ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hτ.2, sub_le_self _ hτ.1⟩
  have hw : wt (retain (1 - τ) good) ≤ wt (retain 1 σ) := by
    intro i g
    rw [wt_retain hx, wt_retain ⟨zero_le_one, le_rfl⟩, one_mul]
    exact h i g
  obtain ⟨h₁, h₂⟩ := W.retain_upper hx hw
  obtain ⟨h₃, h₄⟩ := W.retain_upper hx (retain_mono hx.1 le_rfl hx.2 good)
  rw [abs_sub_le_iff]
  constructor
  · linarith only [h₁, h₄]
  · linarith only [h₂, h₃]

theorem mean_correct (σ : I → FinLaw G) :
    |(FinLaw.pi σ).expect t - W.start - mean W.r (retain 1 σ)| ≤ E := by
  rw [mean, retain_one, ← FinLaw.map_pi σ (fun _ => some), FinLaw.expect_map,
    ← (FinLaw.pi σ).expect_const W.start, ← FinLaw.expect_sub, ← FinLaw.expect_sub]
  exact abs_le.mpr
    ⟨FinLaw.le_expect _ (fun s _ => (abs_le.mp (W.correct s)).1),
      FinLaw.expect_le _ (fun s _ => (abs_le.mp (W.correct s)).2)⟩

end Witness

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
