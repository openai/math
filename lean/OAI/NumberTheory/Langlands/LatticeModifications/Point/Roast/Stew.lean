module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointCount.Count
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Roast
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# High/low revenue with arbitrarily small native coupons

Paper 4 Jets. See also the simpler slope count in `PointCount.Count`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Roast
open Insertion PointCount

variable {X I A B C : Type*} [TopologicalSpace X]
    [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    [Lattice B] [Ranked B] [Lowers B] [OrderBot B]
    [Lattice C] [Ranked C] [Lowers C]
    {P : Surface X A} {M : Surface X B} {Q : Surface X C}
    {q : A → B} {p : ℝ → A → A}

/-- Sufficient masked low support, including the native coupons.
`m` is all native patches; `r` is the allowed loss. -/
def Refund (q : A → B) (x : A) (h m r : ℝ) : Prop :=
  ∃ y : A, x ≤ y ∧ TailLE y ⊥ m ∧ ∀ b ∈ Set.Ioo (0:ℝ) h,
    ∃ z : A, z ≤ lower h y ∧ lower b z = ⊥ ∧
      ∃ δ : ℝ, 0 < δ ∧ δ*(m-r) ≤ clip (q z) ⊥ δ

lemma Refund.floor {x h m r} (ref : Refund q x h m r)
    (im : Image q) (pr : Pref p)
    {c l n e : ℝ} (h0 : 0 < h) (hc : 0 ≤ c) (le : h ≤ l)
    (loss : c*m ≤ l*e)
    (wage : l*n ≤ clip x ⊥ l) :
    h*n ≤ clip (lower c (q x)) ⊥ h + h*(r+e) := by
  obtain ⟨y,xy,tail,coupons⟩ := ref
  have bill : h*(m-r) ≤ gap (q (p h y)) ⊥ := by
    by_contra! gt
    have mr : 0 < m-r := pos_of_mul_pos_right ((gap_nonneg ..).trans_lt gt) h0.le
    obtain ⟨b,lb,ub⟩ := exists_between ((div_pos (sub_pos.mpr gt) mr))
    have gap := (lt_div_iff₀ mr).mp ub
    have bh : b < h := lt_of_mul_lt_mul_right
      (gap.trans_le (sub_le_self _ (gap_nonneg ..))) mr.le
    obtain ⟨z,zy,k,s,ps,g⟩ := coupons b ⟨lb,bh⟩
    linarith only [gap,im.amplify pr ps lb.le bh k zy g]
  have fee : clip x ⊥ c ≤ l*e := by
    refine le_trans ?_ loss
    rcases hc.eq_or_lt with a|a
    · simp [← a]
    exact (clip_mono_left xy _ _).trans (tail c a)
  have food := shallow (x:=x) (r:=n-e) h0 le hc (by linarith only [fee,wage])
  have l := im.clip_loss pr h ((lower_le c x).trans xy)
  rw [im.drop] at l
  linarith only [l,bill,food,tail h h0]

/-- `n i`: deserved rate for region i, through the slot-appropriate
`raise`. There is one longer raise; taps the native refund. -/
structure Served (a : Roast X I) (P : Surface X A)
    (Q : Surface X C) (cold : I) (δ κ K H c : ℝ) (n : I → ℝ) : Prop where
  good : a.Good H
  low : a.Stake P cold δ K H (raise δ K * n cold)
  high {i} : i ≠ cold → a.Stake Q i δ κ H (raise δ κ * n i)
  cool (i) : i ≠ cold → ∀ x ∈ a.region i, a.top x ≤ c
  untaxed : ∀ x ∈ a.hall, a.share cold x = 0

variable [Fintype I]

lemma Served.feast {a : Roast X I} {cold δ κ K H c n}
    (ok : a.Served P Q cold δ κ K H c n)
    (hr : P.Rich a.hall) (mr : M.Rich a.hall)
    (priced : ∀ i ≠ cold, a.Earns M Q i δ κ H)
    (im : Image q) (pr : Pref p)
    (q_cold : q (P.env (a.region cold) a.top) = M.env (a.region cold) a.top)
    {m r} (ref : Refund q (P.env (a.region cold) a.top) (raise δ κ) m r)
    (d : 0 ≤ δ) (h : 0 < raise δ κ) (hc : 0 ≤ c)
    (le : raise δ κ ≤ raise δ K)
    {e} (loss : c*m ≤ raise δ K*e) :
    raise δ κ * ((∑ i, n i)-(r+e)) ≤ clip (M.env a.hall a.top) ⊥ (raise δ κ) := by
  classical
  have cash := ref.floor im pr h hc le loss (ok.good.uncharged hr d ok.low ok.untaxed)
  rw [q_cold] at cash
  let cut := fun i => raise δ κ * n i - (if i = cold then raise δ κ*(r+e) else 0)
  have win (i) : cut i ≤ (a.sale (raise δ κ)).gain M i := by
    unfold cut
    split
    · subst i
      exact (sub_le_iff_le_add.mpr cash).trans (ok.good.floor mr cold hc h.le ok.cool)
    · rw [sub_zero]
      exact ok.good.gain mr d (priced i ‹_›) (ok.high ‹_›)
  apply le_trans _ ((ok.good.law mr _).le_clip cut win)
  simp only [cut, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← mul_sub, le_refl]
