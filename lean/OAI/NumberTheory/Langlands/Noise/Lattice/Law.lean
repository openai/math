module

public import OAI.NumberTheory.Langlands.Noise.Lattice.Weight
public import OAI.NumberTheory.Langlands.Noise.Lattice.Chart.Sim
public import OAI.NumberTheory.Langlands.Noise.Lattice.Quadratic

/-!
# Lattice noise weights and the exact cloud identities

Weights are truncated, active Gaussian and inactive Laplace-type.
Truncation is coordinate-wise and independent of covariance and temperature,
to preserve products and continuity exactly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Lattice

open ArithmeticGeometry.Langlands

open NumberField Module

variable {E K : Type} [Field E] [NumberField E]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open Real (exp)
open Cloud

variable {S : Setup E K} {k D n : ℕ}

open Probability.Langlands.Cov
open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι κ : Type} [Fintype ι] [Fintype κ]

local notation "A" => Word K k

namespace Params

variable (p : Params S k D n)

def decode (x : A) : S.ring :=
  Classical.epsilon (fun y ↦ p.Box 1 y ∧ S.red k y = x)

def Hit (i : ℕ) (x : A) : Prop :=
  ∃ y, p.Box 1 y ∧ S.red k y = x ∧ y ∈ S.lat (D^i)

lemma hit_zero (i) : p.Hit i 0 :=
  ⟨0, p.box_zero zero_le_one, map_zero _, (S.lat _).zero_mem⟩

lemma decode_eq {x y} (h : p.Box 1 y) (e : S.red k y = x) :
    p.decode x = y := by
  obtain ⟨h', e'⟩ : p.Box 1 (p.decode x) ∧ S.red k (p.decode x) = x :=
    Classical.epsilon_spec (p := fun z ↦ p.Box 1 z ∧ S.red k z = x) ⟨y,h,e⟩
  exact p.red_inj h' h (e'.trans e.symm)

@[simp] lemma decode_zero : p.decode 0 = 0 := p.decode_eq (p.box_zero zero_le_one) (map_zero _)

variable (l : ι → ℕ)

structure Lift (x : ι → A) (y : ι → S.ring) : Prop where
  box (i) : p.Box 1 (y i)
  red (i) : S.red k (y i) = x i
  mem (i) : y i ∈ S.lat (D ^ l i)

omit [Fintype ι] in
lemma lifted {x} (h : ∀ i, p.Hit (l i) (x i)) : p.Lift l x (p.decode ∘ x) := by
  choose y hb hr hm using h
  have : p.decode ∘ x = y := funext fun i ↦ p.decode_eq (hb i) (hr i)
  rw [this]
  exact ⟨hb, hr, hm⟩

variable (Q : Point ι) (t : ℝ)

def cost (i : ℕ) (y : S.ring) : ℝ := ‖S.off y‖ / p.width i

lemma cost_nonneg (i y) : 0 ≤ p.cost i y := div_nonneg (norm_nonneg _) (p.width_pos _).le

def energy (y : ι → S.ring) : ℝ :=
  penalty Q t (S.act ∘ y) + ∑ i, p.cost (l i) (y i)

lemma energy_nonneg (y) : 0 ≤ p.energy l Q t y :=
  add_nonneg (penalty_nonneg ..) (Finset.sum_nonneg fun _ _ ↦ p.cost_nonneg ..)

@[simp] lemma energy_zero : p.energy l Q t 0 = 0 := by
  simp [energy, show S.act ∘ (0 : ι → S.ring) = 0 from funext fun _ ↦ map_zero _, cost]

open Classical

def weight : Weight (ι → A) where
  val x := if ∀ i, p.Hit (l i) (x i) then Real.exp (-p.energy l Q t (p.decode ∘ x)) else 0
  nonneg x := by split <;> positivity
  le x := by
    split
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (p.energy_nonneg ..))
    · norm_num
  anchor := ⟨0, by simp [hit_zero,
    show p.decode ∘ (0 : ι → A) = 0 from funext fun _ ↦ p.decode_zero]⟩

lemma weight_eq (x) : (p.weight l Q t).val x =
    if ∀ i, p.Hit (l i) (x i) then Real.exp (-p.energy l Q t (p.decode ∘ x)) else 0 := rfl

lemma weight_lift {x y} (h : p.Lift l x y) :
    (p.weight l Q t).val x = Real.exp (-p.energy l Q t y) := by
  rw [weight_eq, ite_eq_left (fun i ↦ ⟨_, h.box i, h.red i, h.mem i⟩),
    show p.decode ∘ x = y from funext fun i ↦ p.decode_eq (h.box i) (h.red i)]

lemma typical {x} (h : Real.exp (-p.B) < (p.weight l Q t).val x) :
    ∃ y, p.Lift l x y ∧ p.energy l Q t y ≤ p.B := by
  rw [weight_eq] at h
  split at h
  · rename_i hx
    rw [Real.exp_lt_exp, neg_lt_neg_iff] at h
    exact ⟨_, p.lifted l hx, h.le⟩
  · exact (h.not_ge (Real.exp_pos _).le).elim

def noise := (p.weight l Q t).law

lemma continuous : Continuous (Function.uncurry (p.noise l)) := by
  refine Weight.continuous (fun z : Point ι × ℝ ↦ p.weight l z.1 z.2) ?_
  intro x
  simp only [weight_eq]
  split
  · exact ((continuous_penalty _).add continuous_const).neg.rexp
  · exact continuous_const

lemma even (x) : p.noise l Q t (-x) = p.noise l Q t x := by
  simp only [noise, Weight.mass]
  suffices ∀ a, (p.weight l Q t).val a ≤ (p.weight l Q t).val (-a) by
    rw [le_antisymm (show _ from by simpa using this (-x)) (this x)]
  intro a
  by_cases h : ∀ i, p.Hit (l i) (a i)
  · have hy := p.lifted l h
    have hy' : p.Lift l (-a) (-(p.decode ∘ a)) :=
      ⟨fun i ↦ (hy.box i).neg, fun i ↦ by rw [Pi.neg_apply, map_neg, hy.red]; rfl,
        fun i ↦ (S.lat _).neg_mem (hy.mem i)⟩
    rw [p.weight_lift _ _ _ hy, p.weight_lift _ _ _ hy']
    generalize p.decode ∘ a = y
    simp [energy, show S.act ∘ (-y) = -(S.act ∘ y) from funext fun _ ↦ map_neg ..,
      penalty_neg, cost]
  · rw [weight_eq, ite_eq_right h]
    exact (p.weight ..).nonneg _

lemma shift (s) : p.noise l (scale s Q) t = p.noise l Q (t+s) := by
  ext x
  symm
  refine Weight.transport _ _ (Equiv.refl _) ?_ x
  intro z
  simp [weight_eq, energy, penalty_scale]

lemma reindex (e : ι ≃ κ) (x) :
    p.noise (l ∘ e.symm) (Q.reindex e) t (x ∘ e.symm) = p.noise l Q t x := by
  refine (p.weight l Q t).transport (p.weight (l ∘ e.symm) (Q.reindex e) t)
    (e.arrowCongr (Equiv.refl _)) ?_ x
  intro z
  change (p.weight _ _ _).val (z ∘ e.symm) = _
  rw [weight_eq, weight_eq]
  have h : (∀ i, p.Hit ((l ∘ e.symm) i) ((z ∘ e.symm) i)) ↔ ∀ i, p.Hit (l i) (z i) :=
    by symm; exact e.symm.surjective.forall
  simp only [h, energy, ← Function.comp_assoc, penalty_reindex]
  rw [← e.symm.sum_comp (fun i ↦ p.cost (l i) ((p.decode ∘ z) i))]
  rfl

lemma prod (m : κ → ℕ) (R : Point κ) (x) :
    p.noise (Sum.elim l m) (Q.prod R) t x =
      p.noise l Q t (x ∘ Sum.inl) * p.noise m R t (x ∘ Sum.inr) := by
  refine Weight.prod (p.weight (Sum.elim l m) (Q.prod R) t)
    (p.weight l Q t) (p.weight m R t) (Equiv.sumArrowEquivProdArrow ..) ?_ x
  intro z
  change _ = (p.weight ..).val (z ∘ Sum.inl) * (p.weight ..).val (z ∘ Sum.inr)
  have h : p.energy (Sum.elim l m) (Q.prod R) t (p.decode ∘ z) =
      p.energy l Q t (p.decode ∘ (z ∘ Sum.inl)) + p.energy m R t (p.decode ∘ (z ∘ Sum.inr)) := by
    rw [energy, penalty_prod, Fintype.sum_sum_type, add_add_add_comm]
    rfl
  rw [weight_eq, h, neg_add, Real.exp_add, weight_eq, weight_eq]
  simp [Sum.forall, ← ite_and, and_comm]

end Params

namespace Chart

variable {p : Params S k D n} (c : Chart p)

def cloud : Cloud S k D where
  lin := c.lin
  corr := c.corr
  noise := p.noise

lemma identities : c.cloud.Identities where
  lin_zero := c.lin_zero
  lin_apply_zero := c.lin_zero_input
  corr_apply_zero := c.corr_zero
  continuous := p.continuous
  even := p.even
  reindex := p.reindex
  prod l m Q R t := p.prod l Q t m R
  shift l Q R t s h := by
    have e : R = scale s Q := Point.ext h
    rw [e]
    exact p.shift l Q t s

lemma clean : c.cloud.palette.Clean where
  lin_add _ _ := c.lin_add ..
  lin_mul := c.lin_mul
  lin_fewAdd _ := c.lin_fewAdd _
  lin_coeff := c.lin_coeff
  corr_coeff h _ := c.corr_coeff h

lemma sim_arrow {i j z f} (h : c.cloud.palette.Arrow i j z f) : c.Sim i j z f := by
  induction h with
  | lin hz => exact c.sim_lin _ _ (hz.trans p.h.coeff)
  | mul hij hu => exact c.sim_mul hij hu
  | corr hij _ hu => exact c.sim_corr hij hu
  | neg _ ih => exact ih.neg

lemma sim_tip {i j z f} (h : c.cloud.Tip i j z f) : c.Sim i j z f := by
  induction h with
  | zero => exact c.sim_zero ..
  | arrow h => exact c.sim_arrow h
  | lin hz => exact c.sim_lin _ _ (hz.trans p.h.reach_le)
  | neg _ ih => exact ih.neg

end Chart
end OAI.NumberTheory.Langlands.Noise.Lattice
