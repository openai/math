module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

namespace OAI

/-!
# Clifford trace identities in index notation

Here m_i is Clifford multiplication by the i-th orthonormal basis
vector, and n_i the opposite-chirality Clifford multiplication. We
isolate the small algebraic facts needed for the second-order formulas.
-/
public section
namespace Yamabe.Dirac.CliffordIndex
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- One-sided Clifford relation, in basis form. -/
@[expose] def Law (m : ι → S →L[ℝ] T) (n : ι → T →L[ℝ] S) : Prop :=
  ∀ i j v, n i (m j v) + n j (m i v) =
    (-2 : ℝ) • ((if i = j then (1 : ℝ) else 0) • v)

variable {m : ι → S →L[ℝ] T} {n : ι → T →L[ℝ] S}

/-- Clifford contraction of a second derivative; trace and alternation. -/
theorem Law.weitz (h : Law m n) (H F : ι → ι → S)
    (hF : ∀ i j, F i j = H i j - H j i) :
    ∑ i, ∑ j, n i (m j (H i j)) =
      -(∑ i, H i i) + (2 : ℝ)⁻¹ • (∑ i, ∑ j, n i (m j (F i j))) := by
  have key : (∑ i, ∑ j, n i (m j (H i j))) + (∑ i, ∑ j, n i (m j (H j i))) =
      (-2 : ℝ) • ∑ i, H i i := by
    rw [show (∑ i, ∑ j, n i (m j (H j i))) =
      ∑ i, ∑ j, n j (m i (H i j)) from sum_comm]
    simp_rw [← sum_add_distrib, h _ _ _]
    simp [← smul_sum]
  rw [← eq_sub_iff_add_eq'] at key
  simp_rw [hF, map_sub, sum_sub_distrib]
  rw [key]
  module

private theorem neg_trace (h : Law m n) (r : ι → ι → ℝ)
    (hr : ∀ i j, r i j = r j i) (v : S) :
    (∑ i, ∑ j, r i j • n i (m j v)) = -((∑ i, r i i) • v) := by
  have hF : ∀ i j, (0 : S) = r i j • v - r j i • v := by
    intro i j
    rw [hr i, sub_self]
  simpa [sum_smul] using h.weitz (fun i j ↦ r i j • v) (fun _ _ ↦ 0) hF

omit [DecidableEq ι] [NormedSpace ℝ S] in
private theorem cyc_sum (f : ι → ι → ι → S) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ i, ∑ j, ∑ k, f k i j := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

omit [DecidableEq ι] in
private theorem bianchi_vanish (f : ι → ι → ι → ℝ) (q : ι → ι → ι → S)
    (hf : ∀ i j k, f i j k + f j k i + f k i j = 0)
    (hq : ∀ i j k, q i j k = q j k i) :
    (∑ i, ∑ j, ∑ k, f i j k • q i j k) = 0 := by
  let s := ∑ i, ∑ j, ∑ k, f i j k • q i j k
  have h : s + s + s = 0 := by
    calc
      _ = _ := congrArg₂ (· + ·)
        (congrArg (s + ·) ((cyc_sum _).trans (cyc_sum _))) (cyc_sum _)
      _ = 0 := by
        dsimp only [s]
        simp_rw [← sum_add_distrib]
        refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ sum_eq_zero fun k _ ↦ ?_
        rw [← hq i j k, hq k i j, ← add_smul, ← add_smul, hf, zero_smul]
  have h3 : ((1 : ℝ) + 1 + 1) • s = 0 := by rw [add_smul, add_smul, one_smul, h]
  exact (smul_eq_zero.mp h3).resolve_left (by norm_num)

private noncomputable def d (i j : ι) : ℝ := if i = j then 1 else 0

omit [Fintype ι] in
private lemma d_symm (i j : ι) : d i j = d j i := by simp [d, eq_comm]

/-- Triple product corrected by its traces. -/
private noncomputable def triple (m : ι → S →L[ℝ] T) (n : ι → T →L[ℝ] S)
    (w : T) (i j k : ι) : S :=
  n i (m j (n k w)) + d i j • n k w + d j k • n i w - d i k • n j w

omit [Fintype ι] in
private lemma triple_cyc (h : Law m n) (h' : Law n m) (w : T) (i j k : ι) :
    triple m n w i j k = triple m n w j k i := by
  have h₁ : n i (m j (n k w)) = (-2 : ℝ) • (d i j • n k w) - n j (m i (n k w)) :=
    eq_sub_iff_add_eq.mpr (h _ _ _)
  have h₂ : m i (n k w) = (-2 : ℝ) • (d i k • w) - m k (n i w) :=
    eq_sub_iff_add_eq.mpr (h' _ _ _)
  unfold triple
  rw [h₁, h₂, map_sub, map_smul, map_smul, d_symm k i, d_symm j i]
  simp only [neg_smul, two_smul ℝ]
  abel

private lemma triple_trace (h : Law m n) (h' : Law n m) (w : T)
    (f : ι → ι → ι → ℝ)
    (hs : ∀ i j k, f i j k = -f j i k)
    (hc : ∀ i j k, f i j k + f j k i + f k i j = 0) :
    (∑ i, ∑ j, ∑ k, f i j k • n i (m j (n k w))) =
      (-2 : ℝ) • (∑ i, (∑ j, f i j j) • n i w) := by
  have van := bianchi_vanish f _ hc (triple_cyc h h' w)
  simp only [triple, smul_sub, smul_add, sum_sub_distrib, sum_add_distrib] at van
  have hd (i j k : ι) : f i j k • (d i j • n k w) = 0 := by
    by_cases hij : i = j
    · subst j
      have hf0 : f i i k = 0 := eq_zero_of_neg_eq (hs i i k).symm
      rw [hf0, zero_smul]
    · simp [d, hij]
  simp only [hd, sum_const_zero, add_zero] at van
  simp [d] at van
  have sw : (∑ i, ∑ j, f i j i • n j w) = -(∑ i, ∑ j, f i j j • n i w) := by
    rw [sum_comm]
    simp_rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [hs, neg_smul]
  rw [sw, sub_eq_zero, ← eq_sub_iff_add_eq] at van
  simp_rw [sum_smul]
  rw [van, neg_smul, two_smul ℝ]
  abel

/-- Clifford contraction of algebraic Riemann curvature. The last two
indices reduce curvature to spin curvature; the result is then twice the
scalar curvature. Positive curvature convention `R i j j i`. -/
theorem Law.riemann (h : Law m n) (h' : Law n m) (R : ι → ι → ι → ι → ℝ)
    (hij : ∀ i j k l, R i j k l = -R j i k l)
    (hkl : ∀ i j k l, R i j k l = -R i j l k)
    (hc : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (v : S) :
    (∑ i, ∑ j, ∑ k, ∑ l, R i j k l • n i (m j (n k (m l v)))) =
      (2 : ℝ) • ((∑ i, ∑ j, R i j j i) • v) := by
  let r (i l : ι) := ∑ j, R i j j l
  have hs (i l : ι) : r i l = r l i := by
    refine sum_congr rfl fun j _ ↦ ?_
    have hd : R l i j j = 0 := eq_zero_of_neg_eq (hkl l i j j).symm
    have hb := hc i j l j
    rw [hd, add_zero, hkl i j, hij j l, hkl l j, neg_neg] at hb
    exact (neg_add_eq_zero.mp hb)
  calc
    _ = ∑ l, ∑ i, ∑ j, ∑ k, R i j k l • n i (m j (n k (m l v))) := by
      symm
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ cyc_sum _
    _ = ∑ l, (-2 : ℝ) • (∑ i, r i l • n i (m l v)) :=
      sum_congr rfl fun l _ ↦ triple_trace h h' _ (fun i j k ↦ R i j k l)
        (fun i j k ↦ hij i j k l) (fun i j k ↦ hc i j k l)
    _ = _ := by rw [← smul_sum, sum_comm, neg_trace h r hs, neg_smul, smul_neg, neg_neg]

end Yamabe.Dirac.CliffordIndex

end

end OAI
