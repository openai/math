module

import Mathlib.Algebra.BigOperators.Field
import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Torch
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Facet
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Timeline
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.TiltBook
import Mathlib.Tactic.Linarith

/-! # Reader at all corners -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Fock
open scoped Ac
open Fock Recording Obstruction

variable {C M E : Ac.{0}} [Abel C] [Abel M] [Abel E] [Tensor C]
variable {A : Auditorium C M} {b : Reed E}
variable {I L : Type} [Fintype I]


variable {T : E} [Fintype L] [LinearOrder L]
variable {f : Facet A b I}

private lemma prob_mul {x y z : ℝ} (h : y = 0 → x = 0) :
    (y/z) * (x/y) = x/z := by
  by_cases w : y = 0
  · simp [h w]
  · rw [div_mul_eq_mul_div, mul_div_cancel₀ _ w]

lemma Facet.Pair.valid (g : f.Pair T) {P : Layers T L} {d : L → E → ℝ}
    {q : Params} {N gain cost c : ℝ}
    (vp : P.Valid) (t : Torch b P.obj d N gain cost)
    (c0 : 0 < c)
    (d0 : ∀ l X, |d l X| ≤ b.mass X)
    (reads : ∀ l, f.Tilts (d l) c q.δ)
    (pos : 0 < b.r T)
    (mean : |b.deg T/b.r T| ≤ 16)
    (n : 0 ≤ N) (h : 64 ≤ q.H) (s : 64+2*N ≤ q.S)
    (δ0 : 0 ≤ q.δ)
    (cheap : 2*q.S*cost / b.r T ≤ q.H^2)
    (many : q.H^32 ≤ (gain/c/b.r T)*√q.K) :
    ∃ (B : Obstruction.Book M I L) (t : Obstruction.Tally L), B.Valid A.w A.r q.H q.δ ∧ t.Fits q ∧
      (g.reader P).Valid A.r B t q.H q.S := by
  let r := b.r T
  let p l := b.r (P.obj l)
  let m := b.deg T / r
  let x l := b.deg (P.obj l) - m*p l
  let y l := |d l (P.obj l)|/c
  have zero (l) (w : p l = 0) : b.mass (P.obj l) = 0 := Reed.mass_zero (t.lo l) (t.hi l) w
  have zx (l) (w : p l = 0) : x l = 0 := by
    unfold x; rw [w,mul_zero,sub_zero]
    exact abs_nonpos_iff.mp ((b.ok.deg_le _).trans_eq (zero l w))
  have zy (l) (w : p l = 0) : y l = 0 := by
    have e := abs_nonpos_iff.mp ((d0 l _).trans_eq (zero l w))
    simp [y,e]
  obtain ⟨B,bv,tilt,base,wage⟩ := f.book reads P.obj δ0 mean h
  obtain ⟨a,soft,loss⟩ := t.soft
  have s0 : 0 < q.S := by linarith only [s,n]
  let v : Obstruction.Tally L := ⟨fun l => p l/r, fun l => x l/p l, fun l => y l/p l,
    fun l => tab q.S (p l) (a l)⟩

  have lim (l) := tab_le s0 (b.r.nonneg _) (soft l).nn (r := p l)
  have fit : v.Fits q := by
    refine ⟨fun l => div_nonneg (div_nonneg (abs_nonneg _) c0.le) (b.r.nonneg _),
      fun l => (lim l).1, ?_,?_,?_⟩
    · simp only [v,prob_mul (zx _),←Finset.sum_div]
      have pr : ∑ l, p l = b.r T := sum_adds vp (fun _ _ _ _ _ h => b.r.add h)
      unfold x
      rw [Finset.sum_sub_distrib,←Finset.mul_sum,pr,sum_adds vp b.ok.adds]
      unfold m r
      rw [div_mul_cancel₀ _ pos.ne',sub_self,zero_div]
    · simp only [v,div_mul_eq_mul_div,←Finset.sum_div]
      refine le_trans (div_le_div_of_nonneg_right ?_ pos.le) cheap
      refine le_trans ?_ (mul_le_mul_of_nonneg_left loss
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) s0.le))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => (mul_comm ..).trans_le (lim l).2
    · simp only [v,prob_mul (zy _),←Finset.sum_div]
      unfold y
      rw [←Finset.sum_div]
      exact many.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right t.score c0.le) pos.le) (Real.sqrt_nonneg _))
  let R := g.reader P
  have e (ξ) : A.r (A.w.see (A.w.act (R.left ξ) R.right)) = r :=
    (A.r_see _).trans ((A.m.iso (g.u ξ)).symm.trans (f.rank ..))
  have rl (ξ l) : A.r (A.w.see ((R.page ξ).obj l)) = p l :=
    (A.r_see _).trans (f.rank ..)
  have mul (u : L → ℝ) (w : ∀ l, p l = 0 → u l = 0) l : u l = u l/p l*p l := by
    by_cases h : p l = 0
    · simp [w l h]
    · exact (div_mul_cancel₀ _ h).symm
  refine ⟨B,v,bv,fit,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun ξ => (Layers.link_move _ _).valid (vp.map (f.exact ξ))
  · exact fun ξ => pos.trans_eq (e ξ).symm
  · intro ξ l
    rw [rl,e]; exact (div_mul_cancel₀ _ pos.ne').symm
  · intro ξ l
    rw [rl]; exact (base _ _).trans (mul x zx l)
  · intro ξ l
    rw [rl]; exact (wage ..).trans (mul y zy l)
  · exact fun ξ l => f.light ξ tilt n h s (t.hi l) (t.lo l) (soft l)

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
