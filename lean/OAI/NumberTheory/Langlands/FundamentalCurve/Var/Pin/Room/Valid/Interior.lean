module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Leaves
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Bench.Sprout

/-!
Apply Chip inequality to the refinement.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Pin
open Kite
open scoped ENNReal

variable {M : ModeAlg} {ι L : Type} [Fintype ι]
variable [CompleteLattice L] [Ranked L] [CutOK L] {n : ℕ}

namespace Room.Valid

open FlagChain

private lemma finish {d b t cost gain w W l e E pin res cap ε : ℝ}
    (hd : 1 ≤ d) (hb : 0 < b) (ht : 0 < t)
    (net : b*gain - d*w - b*cost ≤ l + b*pin - t*res + ε)
    (budget : d^2*W - 2*d*l ≤ cap)
    (cov : e + l ≤ E)
    (chip : E + b*pin ≤ 8*b/t * (d^2*W - 2*d*E) + t*res) :
    b*gain ≤ b * ((d*w-e)/b + 8/t * (cap - 2*d*e) + cost) + ε := by
  have q : d^2*W - 2*d*E ≤ cap - 2*d*e := by
    linarith only [budget, mul_le_mul_of_nonneg_left cov (zero_le_one.trans hd)]
  rw [mul_add b, mul_add b, mul_div_cancel₀ _ hb.ne']
  rw [← mul_assoc b, ← mul_div_assoc, mul_comm b 8]
  linarith only [net, chip, cov, mul_le_mul_of_nonneg_left q (show 0 ≤ 8*b/t by positivity)]

theorem interior {r : Room M ι L} (h : r.Valid) {G : FlagChain L n}
    (hg : r.regular G) {Y} (hy : M.PD Y) (hx : M.PD (Y - r.X))
    (hw : r.w G Y ≠ ∞) : r.HC G Y := by
  intro B T hB hT V C hV hC p J _ t ht K hk
  apply le_of_mul_le_mul_left _ hB
  apply le_of_forall_pos_le_add
  intro ε hε
  have a := h.ready hg hy hw
  have hs : 0 < ε / (n + 1 : ℝ) := by positivity
  choose m F f using fun i => Bench.sprout (a i) h.D_one hB hT
    (V := V i) (hV i) (C i) (p i) ht (K := K i) (hk i) hs

  have hf (i) := (f i).leg
  have hp (i) := (f i).pos
  have d (i j) := h.dict hg hf hp i j Y
  have wh : r.w (G.flatten F) Y ≠ ∞ := by
    refine ENNReal.sum_ne_top.mpr (fun k _ => ?_)
    obtain ⟨⟨i,j⟩,rfl⟩ := finSigmaFinEquiv.surjective k
    rw [(d i j).w]
    exact (f i).fin j

  have v (k) : r.h (leaves F V k).val ≠ ⊥ := by
    obtain ⟨⟨i,j⟩,rfl⟩ := finSigmaFinEquiv.surjective k
    rw [leaves_at]
    exact projected (a i).horizontal (fun k => (a i).extends_cut (hf i k))
      (x := V i) (hV i) j
  have c (k) : r.reg (leaves F C k).val := by
    obtain ⟨⟨i,j⟩,rfl⟩ := finSigmaFinEquiv.surjective k
    rw [leaves_at]
    exact projected (a i).good (hf i) (x := C i) (hC i) j

  have chip := h.chip _ _ hy hx (regular_leaves hg hf) wh B T hB hT _ _ v c
  rw [w, ENNReal.toReal_sum (ENNReal.sum_ne_top.mp wh)] at chip
  simp only [sum_finSigma, leaves_at, fun i j => (d i j).pin, fun i j => (d i j).w,
    fun i j => (d i j).residual] at chip

  rw [error, w, ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hw)]
  refine finish h.D_one hB hT ?_ ?_ (h.residual_leaves hg hf hp hx.psd) chip
  · have net := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (f i).net)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at net
    apply net.trans
    apply add_le_add (le_refl _)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hε]
  · simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      G.rk_top_cell, G.sum_mass] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => (f i).budget)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Room.Valid
