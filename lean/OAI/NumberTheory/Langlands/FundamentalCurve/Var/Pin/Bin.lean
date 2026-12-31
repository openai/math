module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Perk

/-!
Centered cell and HN bin desiderata.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Pin
open Kite
open scoped ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {n : ℕ}
variable {p : L → Prop} {d e : L → ℝ}

variable (F : FlagChain L n)

def project (i : Fin n) (x : L) : F.Cell i := RankIcc.cut (F.le i) x

def inc (d : L → ℝ) (i : Fin n) := d (F.hi i) - d (F.lo i)

def rate (d : L → ℝ) (i : Fin n) := inc F d i / F.mass i

def trim (d : L → ℝ) (i : Fin n) (x : F.Cell i) :=
  cellD d (F.le i) x - rate F d i * rk x

def cash (p : L → Prop) (d : L → ℝ) (i : Fin n) :=
  fuel (cellP p (F.le i)) (trim F d i)

def peak (p : L → Prop) (d : L → ℝ) (i : Fin n) :=
  rawProfit (cellP p (F.le i)) (trim F d i) 0

omit [CutOK L] in
lemma rate_inc (d : L → ℝ) (i : Fin n) :
    F.mass i * rate F d i = inc F d i := by
  by_cases h : F.mass i = 0
  · have he := eq_of_le_of_rk_ge (F.le i) (sub_nonpos.mp h.le)
    simp [h, inc, he]
  rw [rate, mul_div_cancel₀ _ h]

variable {F}

lemma cash_value {i} (f : FiniteFuel (cellP p (F.le i)) (cellD d (F.le i))) :
    FiniteFuel (cellP p (F.le i)) (trim F d i) ∧
    (cash F p d i).toReal =
      (cellFuel p d (F.le i)).toReal - F.mass i * rate F d i ^ 2 := by
  refine ⟨⟨?_, (about_ne_top f.isRaw _).mpr f.ne⟩,
    about_mean f.isRaw f.ne (F.rk_top_cell i) (rate_inc F d i).symm⟩
  unfold trim
  simpa [sub_eq_add_neg] using f.isRaw.shift (-rate F d i)

omit [Ranked L] [CutOK L] in
lemma projected (h : GoodRaw p d) (hc : ∀ k, p (F.cut k)) {x} (hx : p x) (i) :
    cellP p (F.le i) (project F i x) :=
  h.sup (h.inf hx (hc _)) (hc _)

structure Bin (F : FlagChain L n) (p : L → Prop) (d : L → ℝ) (δ : ℝ) : Prop where
  pos : ∀ i, 0 < F.mass i
  leg : ∀ k, p (F.cut k)
  anti : Antitone (rate F d)
  finite : ∀ i, FiniteFuel (cellP p (F.le i)) (cellD d (F.le i))
  add : ∑ i, (cellFuel p d (F.le i)).toReal = (fuel p d).toReal
  quiet : ∑ i, (cash F p d i).toReal ≤ δ
  low : ∑ i, peak F p d i ≤ δ

lemma Bin.support {δ} (b : Bin F p d δ) (g : GoodRaw p d) {x} (hx : p x) :
    d x ≤ ∑ i, rate F d i * rk (project F i x) + δ := by
  refine (F.le_sum_cellD g b.leg hx).trans ((add_le_add_right b.low _).trans' ?_)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have := (cash_value (b.finite i)).1.isRaw.net_le (projected g b.leg hx i) 0
  simpa only [trim, zero_mul, sub_zero, sub_le_iff_le_add'] using! this

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin
