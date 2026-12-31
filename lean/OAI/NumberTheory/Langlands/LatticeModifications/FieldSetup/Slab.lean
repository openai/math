module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.After
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating over frequency slabs

Slabs with endpoints r,s contribute both their length and their exponential mass.
A partition modulo period allows reading affine functions of unfolded exponential frequency,
with coefficients depending on the slab.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Digit Set MeasureTheory Real

variable (p : ℕ) [Fact p.Prime]

private def shell (r u : ℝ) := exp (u + after p r u * logP p)

private lemma periodic_totals {f : ℝ → ℝ} (hf : Function.Periodic f (logP p)) (r : ℝ)
    (h : IntegrableOn f (Ioc r (r + logP p))) :
    Totals p f (∫ u in Ioc r (r+logP p), f u) := by
  have le (x) : x ≤ x + logP p := le_add_of_nonneg_right (logP_pos p).le
  constructor
  · exact (hf.intervalIntegrable (logP_pos p).ne'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le r)).mpr h) _ _).1
  · have := hf.intervalIntegral_add_eq (-logP p) r
    rw [intervalIntegral.integral_of_le (le _),intervalIntegral.integral_of_le (le _),
      neg_add_cancel] at this
    exact this

private lemma shell_totals (r : ℝ) :
    Totals p (shell p r) (exp r * (p-1)) := by
  have e : EqOn (shell p r) exp (Ioc r (r+logP p)) := by
    intro u hu
    have h : after p r u = 0 := (after_eq p).mpr (by simpa)
    simp [shell,h]
  have pe : Function.Periodic (shell p r) (logP p) := by
    intro u
    have h := after_turn' p r u 1
    rw [Int.cast_one,one_mul] at h
    rw [shell,shell,h,Int.cast_sub,Int.cast_one]
    ring_nf
  have hi : IntegrableOn exp (Ioc r (r+logP p)) :=
    continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have := periodic_totals p pe r (hi.congr_fun e.symm measurableSet_Ioc)
  rw [setIntegral_congr_fun measurableSet_Ioc e,
      ← intervalIntegral.integral_of_le (le_add_of_nonneg_right (logP_pos p).le),
      integral_exp,exp_add,exp_logP] at this
  rwa [mul_sub,mul_one]

lemma totals_exp_after (r j : ℝ) :
    Totals p (fun u ↦ exp u * (p : ℝ) ^ (after p r (u+j)) / (p-1)) (exp (r-j)) := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have := (shell_totals p (r-j)).mul ((p-1)⁻¹)
  rw [mul_comm (exp (r-j)), inv_mul_cancel_left₀ (sub_ne_zero.mpr hp.ne')] at this
  refine this.congr (fun u _ ↦ ?_)
  beta_reduce
  rw [shell, exp_add, mul_comm _ (logP p), exp_mul,exp_logP,rpow_intCast,after_move]
  ring

/-- Clock slab. -/
@[ext]
structure Slab where
  start : ℝ
  stop : ℝ

namespace Slab

variable (w : Slab)

def length := w.stop - w.start
def mass := exp w.stop - exp w.start

def Hit (k : ℤ) (u : ℝ) := u + k * logP p ∈ Ioc w.start w.stop

/-- Partition modulo period (valid at every point). -/
structure Cover {ι : Type*} (w : ι → Slab) : Prop where
  nonneg (i) : 0 ≤ (w i).length
  tile (u : ℝ) : ∃! z : ι × ℤ, (w z.1).Hit p z.2 u

variable {p} {ι : Type*} {w : ι → Slab}

omit [Fact p.Prime] in
lemma Cover.unique (hw : Cover p w) {u i i' k k'}
    (h : (w i).Hit p k u) (h' : (w i').Hit p k' u) :
    i = i' ∧ k = k' :=
  Prod.mk.inj ((hw.tile u).unique (y₁ := (i,k)) h h')

lemma hit_iff {w : Slab} {u k} :
    w.Hit p k u ↔ after p w.start u ≤ k ∧ k < after p w.stop u := by
  rw [after_le,lt_after]; rfl

lemma Cover.hits_after (hw : Cover p w) {u i k} (h : (w i).Hit p k u) :
    after p (w i).start u = k ∧ after p (w i).stop u = k + 1 := by
  have := hit_iff.mp h
  refine ⟨(hw.unique (hit_iff.mpr ⟨le_rfl,this.1.trans_lt this.2⟩) h).2, ?_⟩
  have := (hw.unique (k := after p (w i).stop u - 1) (i := i)
    (hit_iff.mpr (by omega)) h).2
  omega

lemma Cover.miss (hw : Cover p w) {u i k} (h : (w i).Hit p k u) {i'} (hne : i' ≠ i) :
    after p (w i').start u = after p (w i').stop u :=
  (after_mono p (sub_nonneg.mp (hw.nonneg i'))).eq_or_lt.resolve_right (fun lt ↦
    hne (hw.unique (hit_iff.mpr ⟨le_rfl,lt⟩) h).1)

lemma Cover.totals [Fintype ι] (hw : Cover p w)
    {f : ℝ → ℝ} (j : ℝ) (a b : ι → ℝ)
    (h : ∀ u ∈ slit p, ∀ i k, (w i).Hit p k (u+j) → f u = a i + exp (u + k * logP p) * b i) :
    Totals p f (∑ i, ((w i).length * a i + exp (-j) * (w i).mass * b i)) := by
  classical
  let val (u r) := exp u * (p:ℝ) ^ after p r (u+j) / (p-1)
  let wt i u :=
    a i * ((after p (w i).stop (u+j) : ℝ) - after p (w i).start (u+j)) +
      b i * (val u (w i).stop - val u (w i).start)
  have hv i : Totals p (wt i) ((w i).length * a i + exp (-j) * (w i).mass * b i) := by
    convert (((totals_after_add p _ j).sub (totals_after_add p _ j)).mul (a i)).add
      (((totals_exp_after p _ j).sub (totals_exp_after p _ j)).mul (b i)) using 1
    simp only [length,mass,sub_eq_add_neg,exp_add]
    ring
  refine (Totals.sum hv).congr (fun u hu ↦ ?_)
  obtain ⟨⟨i,k⟩,hik⟩ := (hw.tile (u+j)).exists
  beta_reduce
  rw [h u hu i k hik, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · obtain ⟨h₁,h₂⟩ := hw.hits_after hik
    have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    dsimp at h₁ h₂
    simp only [wt,val,h₁,h₂,Int.cast_add,Int.cast_one,
      zpow_add_one₀ (show (p:ℝ) ≠ 0 by linarith)]
    rw [exp_add, mul_comm _ (logP p), exp_mul,exp_logP,rpow_intCast]
    field_simp [sub_ne_zero.mpr hp.ne']
    ring
  · intro k _ hki
    simp [wt,val,hw.miss hik hki]

end Slab
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
