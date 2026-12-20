module
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Core
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open fwdDiff Function

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

def truncateM (d : ℕ) (f : ℤ → K) (x : ℤ) :=
  ∑ j : Fin d, Ring.choose x j • mcoeff f j

lemma isMahler_truncateM (d : ℕ) (f : ℤ → K) : IsMahler d (truncateM d f) :=
  isMahler_eval _

variable (hv : IsNonarchimedean v)
include hv

lemma truncateM_bound {d : ℕ} {f : ℤ → K} {b : ℝ}
    (h : ∀ x, v (Δ_[1]^[d] f x) ≤ b) (x : ℤ) :
    v (truncateM d f x - f x) ≤ b := by
  have b0 := (v.nonneg _).trans (h 0)
  let S : AddSubgroup K := {
    carrier := {x | v x ≤ b}
    add_mem' := fun {x y} hx hy => (hv x y).trans (max_le hx hy)
    zero_mem' := (map_zero v).le.trans b0
    neg_mem' := fun {x} hx => (v.map_neg x).le.trans hx
  }
  let q := QuotientAddGroup.mk' S
  have hq : IsMahler d (fun x => q (f x)) := by
    funext x; rw [diff_iter_map]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (h x)
  suffices q (truncateM d f x - f x) = 0 from
    (QuotientAddGroup.eq_zero_iff (N:=S) _).mp this
  rw [map_sub, sub_eq_zero]
  refine congrFun (((isMahler_truncateM d f).map q).ext hq ?_) x
  intro i; congr 1; exact (newton_nat f i).symm


omit hv

def MBound (v : AbsoluteValue K ℝ) (t a : ℝ) (f : ℤ → K) : Prop :=
  ∀ (d : ℕ) (x : ℤ), v (Δ_[1]^[d] f x) ≤ a*t^d

namespace MBound
variable {t a b : ℝ} {f g : ℤ → K}

lemma val (hf : MBound v t a f) (x : ℤ) : v (f x) ≤ a := by simpa using hf 0 x
lemma nonneg (hf : MBound v t a f) : 0 ≤ a := (v.nonneg _).trans (hf.val 0)

lemma diff (hf : MBound v t a f) : MBound v t (a*t) (Δ_[1] f) := by
  intro d x; rw [mul_assoc, ← pow_succ']; exact hf (d+1) x

lemma shift (hf : MBound v t a f) (z : ℤ) : MBound v t a (fun x => f (x+z)) := by
  intro d x; rw [fwdDiff_iter_comp_add]; exact hf d _

lemma one (ht : 0 ≤ t) : MBound v t 1 (fun _ => 1) := by
  rintro (_|d) x
  · simp
  rw [((IsMahler.const (1:K)).mono (Nat.succ_pos d) : Δ_[1]^[d+1] (fun _ : ℤ => (1:K)) = 0),
    Pi.zero_apply,map_zero,one_mul]
  exact pow_nonneg ht _

include hv

lemma mul (hf : MBound v t a f) (hg : MBound v t b g) :
    MBound v t (a*b) (fun x => f x * g x) := by
  intro d x
  induction d generalizing f g a b with
  | zero =>
    rw [iterate_zero_apply, map_mul,pow_zero,mul_one]
    exact mul_le_mul (hf.val x) (hg.val x) (v.nonneg _) hf.nonneg

  | succ d ih =>
    rw [iterate_succ_apply,show Δ_[1] (fun x => f x * g x) =
      (fun x => Δ_[1] f x * g (x+1)) + (fun x => f x * Δ_[1] g x) by
        funext; simp only [Pi.add_apply, fwdDiff, sub_mul,mul_sub,sub_add_sub_cancel],
      fwdDiff_iter_add,Pi.add_apply, pow_succ']
    refine (hv _ _).trans (max_le
      ((ih hf.diff (hg.shift _)).trans_eq ?_)
      ((ih hf hg.diff).trans_eq ?_)) <;> ac_rfl

lemma prod {I : Type*} (ht : 0 ≤ t) (f : I → ℤ → K)
    (hf : ∀ i, MBound v t 1 (f i)) (s : Finset I) :
    MBound v t 1 (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one ht
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]; rw [← one_mul (1:ℝ)]
    exact mul hv (hf i) ih

lemma truncate (h : MBound v t 1 f) (d : ℕ) (x : ℤ) :
    v (truncateM d f x - f x) ≤ t^d :=
  truncateM_bound hv (fun i => by simpa only [one_mul] using h d i) x

end MBound
end OAI.NumberTheory.RankCircuits.Pas
