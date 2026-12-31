module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Encoder
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Params.Temperature

/-!
# Gradient budget on the encoder lattice via simultaneous lift substitution
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Encoder

open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {J L I : Type} [Fintype J] [Fintype I]
variable {B : Book M J L} {q : Params} {X : Block W f I} (e : Encoder B q X)
open Finset CubeTrace

def size (p : X.Fiber) := rk p.1 + q.temp * e.mass p.2

lemma size_mod (u v) :
    e.size (u ⊓ v) + e.size (u ⊔ v) = e.size u + e.size v := by
  change rk (u.1 ⊓ v.1) + q.temp * e.mass (u.2 ⊓ v.2) +
    (rk (u.1 ⊔ v.1) + q.temp * e.mass (u.2 ⊔ v.2)) = _
  rw [add_add_add_comm, ← mul_add, mass_mod, add_comm (rk (_ ⊓ _)),
    rk_sup_add_rk_inf]
  rw [mul_add,add_add_add_comm]
  rfl

lemma size_mono : Monotone e.size :=
  fun _ _ h => add_le_add (rk_mono h.1)
    (mul_le_mul_of_nonneg_left (e.mass_mono h.2) e.lab.valid.temp_pos.le)

lemma size_nonneg (u) : 0 ≤ e.size u :=
  add_nonneg (rk_nonneg _) (mul_nonneg e.lab.valid.temp_pos.le (e.mass_nonneg _))

lemma size_le (u) : e.size u ≤ 2 * rk (⊤ : Sb X.out) := by
  rw [two_mul]
  apply add_le_add (rk_mono le_top)
  apply (mul_le_mul_of_nonneg_left (e.mass_le _) e.lab.valid.temp_pos.le).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (rk_nonneg _) e.lab.valid.temp_small

abbrev val := value e.size e.net
abbrev shortfall := deficit e.size e.net


variable {x : J → ℝ} {u v : X.Fiber}

lemma le_val (hx : InCube x) (t p) : e.net x p - t * e.size p ≤ e.val x t := by
  apply le_ciSup (f:=fun p => e.net x p - t * e.size p) _ p
  obtain ⟨c,hc⟩ := e.net_bound hx
  refine ⟨c + |t| * (2 * rk (⊤ : Sb X.out)),?_⟩
  rintro _ ⟨w,rfl⟩
  dsimp only
  rw [sub_eq_add_neg, ← neg_mul]
  exact add_le_add (hc (Set.mem_range_self _))
    (mul_le_mul (neg_le_abs t) (e.size_le _) (e.size_nonneg _) (abs_nonneg _))

lemma shortfall_nonneg (hx : InCube x) (t p) :
    0 ≤ e.shortfall x t p :=
  sub_nonneg.mpr (e.le_val hx t p)

def tax (x : J → ℝ) (u v : X.Fiber) (w : X.Cuts) :=
  q.R * (e.mass v.2 - e.mass u.2) +
    (2 * e.pay x w - e.pay x u.2 - e.pay x v.2)

lemma splice (hx : InCube x) (h : u ≤ v) :
    ∃ w : X.Cuts, u.2 ≤ w ∧ w ≤ v.2 ∧
      ∑ j, |e.grad j v - e.grad j u| ≤ e.tax x u v w ∧
      ∀ j, |e.grad j v - e.grad j u| ≤ q.δ * e.tax x u v w := by
  choose w hw hw' hg using fun i =>
    e.lab.interval (e.dial i) x hx _ _ (h.2 i)
  refine ⟨w,hw,hw',?_⟩
  simp only [grad,tax,pay,mass,X.rk_project _ e.lab.toStudio, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  constructor
  · apply (sum_le_sum (fun _ _ => abs_sum_le_sum_abs ..)).trans
    rw [sum_comm]
    exact sum_le_sum fun i _ => (hg i).1
  · intro j
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => (hg i).2 j)

lemma tax_deficit (hx : InCube x) {w : X.Cuts} (hu : u.2 ≤ w) (hv : w ≤ v.2)
    {t} (ht : |t| ≤ q.span + 1) :
    e.tax x u v w ≤
      (2 * q.R + (q.span + 1) * q.temp) * (e.mass v.2 - e.mass u.2) +
      (e.shortfall x t u + e.shortfall x t v) := by
  obtain ⟨tm,tp⟩ := abs_le.mp ht
  have ku := mul_le_mul_of_nonneg_right tp (mul_nonneg e.lab.valid.temp_pos.le
    (sub_nonneg.mpr (e.mass_mono hu)))
  have kv := mul_le_mul_of_nonneg_right tm (mul_nonneg e.lab.valid.temp_pos.le
    (sub_nonneg.mpr (e.mass_mono hv)))
  have x₁ := e.le_val hx t (u.1,w)
  have x₂ := e.le_val hx t (v.1,w)
  dsimp only [tax,shortfall,deficit,val,size,net] at x₁ x₂ ⊢
  linarith only [x₁,x₂,ku,kv,(abs_le.mp (e.loss_lip u.1 hu)).2,
    (abs_le.mp (e.loss_lip v.1 hv)).1]

lemma tax_bound (hx : InCube x) (h : u ≤ v) {w} (hu : u.2 ≤ w) (hv : w ≤ v.2)
    {t} (ht : |t| ≤ q.span + 1) :
    e.tax x u v w ≤ q.speed *
      (e.size v - e.size u + e.shortfall x t u + e.shortfall x t v) := by
  apply (e.tax_deficit hx hu hv ht).trans
  rw [add_assoc (e.size v - _), mul_add]
  apply add_le_add

  · apply (mul_le_mul_of_nonneg_right e.lab.valid.fast (sub_nonneg.mpr (e.mass_mono h.2))).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans e.lab.valid.speed_one)
    rw [size,size]
    linarith only [rk_mono h.1]
  · exact le_mul_of_one_le_left
      (add_nonneg (e.shortfall_nonneg hx ..) (e.shortfall_nonneg hx ..))
      e.lab.valid.speed_one

lemma trace_good [DecidableEq J] (hn : 0 < rk (⊤ : Sb X.out)) :
    Good e.size e.net e.grad q.speed q.δ (2 * rk (⊤ : Sb X.out)) q.span where
  A_pos := zero_lt_one.trans_le e.lab.valid.speed_one
  δ_pos := e.lab.valid.δ_pos
  R_pos := mul_pos (by norm_num) hn
  T_nn := e.lab.valid.span_pos.le
  r_mono := e.size_mono
  r_bot := e.size_nonneg
  r_top := e.size_le
  r_mod := e.size_mod
  f_bdd _ := e.net_bound
  f_sup _ := e.net_super
  shift x _ j h _ := e.shift x j h
  z_mod := e.grad_mod
  gradient _ hx _ ht _ _ h := by
    obtain ⟨w,hu,hv,lo,hi⟩ := e.splice hx h
    have k := e.tax_bound hx h hu hv ht
    exact ⟨lo.trans k, fun j =>
      (hi j).trans (mul_le_mul_of_nonneg_left k e.lab.valid.δ_pos.le)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Encoder
