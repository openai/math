module

public import OAI.NumberTheory.Langlands.ResolutionRegular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wire optimization and density

An optimized model which only sees visible cuts has dense rational predicates.
The argument uses a large tilt, equivalently a large distance penalty.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped NNReal

namespace ArithmeticIntersections.Arith.Bundle

variable {R : Arith}

/-- Payoff in `tiltSup`. -/
def payoff (A : R.Bundle) (J : List (ℝ≥0 × A.Cut)) (x : ℝ) (p : A.Cut) : EReal :=
  A.d p + ((J.map (fun e => (e.1 : ℝ) * rk (e.2 ⊓ p))).sum : ℝ) - (x * rk p : ℝ)

theorem payoff_penalty (A : R.Bundle) (x : ℝ≥0) (p q : A.Cut) :
    A.payoff [(2*x, p)] x q =
      A.d q + ((x : ℝ) * (rk p - dist p q) : ℝ) := by
  rw [payoff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add]
  congr 2
  rw [dist_eq_rdist, rdist, gap, gap, inf_comm q]
  push_cast
  ring

end ArithmeticIntersections.Arith.Bundle

open ArithmeticIntersections Arith

namespace WireSys.ArithModel

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} (M : S.ArithModel) {X : C}

@[simp] theorem cut_inf (p q : S.pred X) : M.cut (p ⊓ q) = M.cut p ⊓ M.cut q :=
  M.emb.app_inf p q

@[simp] theorem rk_cut (p : S.pred X) : rk (M.cut p) = rk p := M.emb.rk_app p

@[simp] theorem dist_cut (p q : S.pred X) : dist (M.cut p) (M.cut q) = dist p q :=
  M.emb.dist_app p q

def tilt (J : List (ℝ≥0 × S.pred X)) : List (ℝ≥0 × (M.bundle X).Cut) :=
  J.map fun p => (p.1, M.cut p.2)

theorem tiltSup_eq (J : List (ℝ≥0 × S.pred X)) (x : ℝ) :
    M.tiltSup J x = ⨆ p, (M.bundle X).payoff (M.tilt J) x (M.cut p) := by
  simp only [Bundle.payoff, tilt, List.map_map, Function.comp_def, ← cut_inf, rk_cut]
  rfl

theorem tiltSup_le (J : List (ℝ≥0 × S.pred X)) (x : ℝ) :
    M.tiltSup J x ≤ (M.bundle X).tiltSup (M.tilt J) x := by
  rw [tiltSup_eq]
  exact iSup_le fun p => le_iSup ((M.bundle X).payoff (M.tilt J) x) (M.cut p)

theorem optimized_of_dominates
    (h : ∀ ⦃X : C⦄ (J : List (ℝ≥0 × S.pred X)) (x : ℝ) (p : (M.bundle X).Cut),
      ∃ q, (M.bundle X).payoff (M.tilt J) x p ≤
        (M.bundle X).payoff (M.tilt J) x (M.cut q)) :
    M.Optimized := by
  intro X J x
  apply le_antisymm _ (M.tiltSup_le J x)
  rw [tiltSup_eq]
  apply iSup_le
  intro p
  obtain ⟨q, hq⟩ := h J x p
  exact le_iSup_of_le q hq

variable {M}

theorem Optimized.exists_gt {a : EReal} (h : M.Optimized)
    (J : List (ℝ≥0 × S.pred X)) (x : ℝ) (p : (M.bundle X).Cut)
    (hp : a < (M.bundle X).payoff (M.tilt J) x p) :
    ∃ q, a < (M.bundle X).payoff (M.tilt J) x (M.cut q) := by
  rw [← lt_iSup_iff, ← tiltSup_eq, ← h J x]
  exact lt_iSup_iff.mpr ⟨p, hp⟩

theorem Optimized.dense [M.R.Coherent] (h : M.Optimized)
    (hv : ∀ p : S.pred X, (M.bundle X).Visible (M.cut p)) :
    Dense {p : S.pred X | M.d p ≠ ⊥} := by
  intro p
  obtain ⟨c, hc⟩ := Coherent.bounded (M.bundle X)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨q, hq, hdist⟩ := Metric.mem_closure_iff.mp (hv p) ε hε
  change (M.bundle X).Rational q at hq
  let d := M.R.deg ((M.bundle X).sat q).obj
  obtain ⟨x, hx⟩ : ∃ x : ℝ≥0, c - d < ↑x * (ε - dist (M.cut p) q) := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((c - d) / (ε - dist (M.cut p) q))
    exact ⟨n, by rw [NNReal.coe_natCast]; exact (div_lt_iff₀ (by linarith)).mp hn⟩
  let a : ℝ := c + x * (rk p - ε)
  have lt : (a : EReal) < (M.bundle X).payoff [(2*x, M.cut p)] x q := by
    rw [Bundle.payoff_penalty, rk_cut, hq.d_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    unfold a
    unfold d at hx
    linarith only [hx]
  obtain ⟨u, hu⟩ := h.exists_gt [(2*x, p)] x q lt
  change (a : EReal) < (M.bundle X).payoff [(2*x, M.cut p)] x (M.cut u) at hu
  rw [Bundle.payoff_penalty, rk_cut, dist_cut] at hu
  refine ⟨u, ?_, ?_⟩
  · intro hd
    change (M.bundle X).d (M.cut u) = ⊥ at hd
    rw [hd, EReal.bot_add] at hu
    exact not_lt_bot hu
  · by_contra! hdist'
    refine hu.not_ge ?_
    unfold a
    rw [EReal.coe_add]
    exact add_le_add (hc _) (EReal.coe_le_coe <| mul_le_mul_of_nonneg_left
      (sub_le_sub_left hdist' _) x.coe_nonneg)

end WireSys.ArithModel
end OAI.NumberTheory.Langlands
