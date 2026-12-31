module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Quantile scans

`scan` uses physical heights (not divided by the window H), and costs in the
same units (e.g. total shortage divided by a specified mass).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Set

/-- Scan over interval [l,r]. -/
def scanOn (l r α : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun s => s - f s / α) '' Icc l r)

/-- Quantile as in `rates:quantile`, with the mass normalization included
in the argument `f`. -/
def scan (H α : ℝ) (f : ℝ → ℝ) : ℝ := scanOn 0 H α f

variable {l r H α : ℝ} {f : ℝ → ℝ}

lemma scanOn_le (hl : l ≤ r) {x : ℝ} (hx : ∀ s ∈ Icc l r, s - f s / α ≤ x) :
    scanOn l r α f ≤ x :=
  csSup_le ((nonempty_Icc.mpr hl).image _) (by rintro _ ⟨s,hs,rfl⟩; exact hx s hs)

lemma le_scanOn (hα : 0 < α) {c : ℝ} (hc : ∀ s ∈ Icc l r, c ≤ f s)
    {s : ℝ} (hs : s ∈ Icc l r) : s - f s / α ≤ scanOn l r α f :=
  le_csSup (by
    use r - c / α
    rintro _ ⟨t,ht,rfl⟩
    exact sub_le_sub ht.2 ((div_le_div_iff_of_pos_right hα).mpr (hc t ht))) ⟨s,hs,rfl⟩

/-- Minimal criteria on the scanned cost for threshold tests. -/
structure ScanCost (H : ℝ) (f : ℝ → ℝ) : Prop where
  H_nn : 0 ≤ H
  zero : f 0 = 0
  mono : MonotoneOn f (Icc 0 H)

namespace ScanCost

variable (h : ScanCost H f)
include h

lemma nn : ∀ s ∈ Icc 0 H, 0 ≤ f s :=
  fun _ hs => h.zero ▸
    h.mono ⟨le_rfl, h.H_nn⟩ hs hs.1

lemma lower (hα : 0 < α) {s} (hs : s ∈ Icc 0 H) : s - f s / α ≤ scan H α f :=
  le_scanOn hα h.nn hs

lemma mem (hα : 0 < α) : scan H α f ∈ Icc 0 H := by
  constructor
  · simpa [h.zero] using h.lower hα ⟨le_rfl, h.H_nn⟩
  · exact scanOn_le h.H_nn fun _ hs =>
      (sub_le_self _ (div_nonneg (h.nn _ hs) hα.le)).trans hs.2

lemma test (hα : 0 < α) {s} (h0 : 0 ≤ s) (hs : s < scan H α f) :
    f s ≤ H * α := by
  by_contra! bad
  refine hs.not_ge (scanOn_le h.H_nn fun t ht => ?_)
  rcases le_total t s with ht'|ht'
  · exact (sub_le_self _ (div_nonneg (h.nn _ ht) hα.le)).trans ht'
  have c := h.mono ⟨h0, ht'.trans ht.2⟩ ht ht'
  exact le_trans (sub_nonpos.mpr (ht.2.trans ((le_div_iff₀ hα).mpr (bad.le.trans c)))) h0

end ScanCost

lemma ScanCost.scan_congr {g : ℝ → ℝ} (h : EqOn f g (Icc 0 H)) :
    scan H α f = scan H α g :=
  congrArg sSup (image_congr fun _ hs => by rw [h hs])

/-!
We compare a corrected scan, evaluated by scanning `raw` on the fixed
larger interval [-R,R], to an ideal one on [0,H]. If we add `d` to the
raw scan (a moment correction), then it equals a scan on the fixed
smaller interval [-H,2H] over a corrected cost function. This *exact*
equality will matter for tiny moves.
-/

/-- Larger-interval ideal cost has a sufficient slope on the right. -/
structure Brace (H α : ℝ) (f : ℝ → ℝ) : Prop extends ScanCost H f where
  positive : 0 < α
  nonneg (s : ℝ) : 0 ≤ f s
  high (s : ℝ) : H ≤ s → f H + (s - H) * (2 * α) ≤ f s

lemma Brace.high' (h : Brace H α f) {s : ℝ} (hs : H ≤ s) :
    s - f s / α ≤ H - f H / α - (s - H) := by
  have := h.positive
  field_simp
  linarith [h.high s hs]

lemma Brace.lower_all (h : Brace H α f) (s : ℝ) : s - f s / α ≤ scan H α f := by
  rcases le_total s 0 with hs|hs
  · exact (sub_nonpos.mpr (hs.trans (div_nonneg (h.nonneg _) h.positive.le))).trans
      (h.mem h.positive).1
  rcases le_total s H with hx|hx
  · exact h.lower h.positive ⟨hs,hx⟩
  exact (h.high' hx).trans ((sub_le_self _ (sub_nonneg.mpr hx)).trans
    (h.lower h.positive ⟨h.H_nn, le_rfl⟩))

/-- Relation to the scanned raw cost. -/
structure CoversScan (H α R d e : ℝ) (f raw : ℝ → ℝ) : Prop extends Brace H α f where
  width : |d| + 2 * H ≤ R
  small : e / α ≤ H / 2
  close : ∀ s ∈ Icc (-R) R, |raw s - f (s + d)| ≤ e

namespace CoversScan
variable {R d e : ℝ} {raw : ℝ → ℝ} (h : CoversScan H α R d e f raw)
include h

lemma bounded : ∀ s ∈ Icc (-R) R, -e ≤ raw s :=
  fun s hs => by linarith only [(abs_le.mp (h.close s hs)).1, h.nonneg (s+d)]

private lemma left {s} (hs : s ∈ Icc (-R) R) : f (s+d)/α - raw s / α ≤ e/α :=
  by
    rw [← sub_div]
    exact (div_le_div_iff_of_pos_right h.positive).mpr (by linarith only [(abs_le.mp (h.close s hs)).1])

private lemma shift {s} (hs : s ∈ Icc (-H) (2 * H)) : s - d ∈ Icc (-R) R := by
  constructor <;> linarith [hs.1, hs.2, h.H_nn, h.width, le_abs_self d, neg_le_abs d]

private lemma outer {s} (hs : s+d ∉ Icc (-H) (2*H)) :
    s+d - f (s+d) / α ≤ scan H α f - H := by
  simp only [mem_Icc, not_and_or] at hs
  rcases hs with hs|hs
  · linarith only [div_nonneg (h.nonneg (s+d)) h.positive.le, hs, (h.mem h.positive).1]
  · have hz : H ≤ s+d := by linarith [h.H_nn]
    linarith only [h.high' hz, hs, h.lower_all H]

lemma bounded' : ∀ s ∈ Icc (-H) (2*H), -e ≤ raw (s-d) :=
  fun _ hs => h.bounded _ (h.shift hs)

private lemma lo : scan H α f ≤ scanOn (-H) (2*H) α (fun s => raw (s-d)) + e/α :=
  scanOn_le h.H_nn fun s hs => by
    have hs' : s ∈ Icc (-H) (2*H) := by constructor <;> linarith [h.H_nn, hs.1, hs.2]
    refine le_trans ?_ (add_le_add_left (le_scanOn h.positive h.bounded' hs') _)
    change s - f s / α ≤ s - raw (s-d)/α + e/α
    have t := (div_le_div_iff_of_pos_right h.positive).mpr (abs_le.mp (h.close _ (h.shift hs'))).2
    rw [sub_add_cancel, sub_div] at t
    linarith

lemma restrict : scanOn (-R) R α raw + d =
    scanOn (-H) (2*H) α (fun s => raw (s-d)) := by
  apply le_antisymm
  · refine le_sub_iff_add_le.mp <| scanOn_le ?_ fun s hs => ?_
    · linarith [h.H_nn, h.width, abs_nonneg d]
    by_cases hz : s+d ∈ Icc (-H) (2*H)
    · have t := le_scanOn h.positive h.bounded' hz
      simp only [add_sub_cancel_right] at t
      linarith
    linarith only [h.left hs, h.outer hz, h.lo, h.small]
  · refine scanOn_le (by linarith [h.H_nn]) fun s hs => ?_
    linarith only [le_scanOn h.positive h.bounded (h.shift hs)]

lemma abs_le : |scanOn (-R) R α raw + d - scan H α f| ≤ e/α := by
  have hi : scanOn (-R) R α raw ≤ scan H α f + e/α - d :=
    scanOn_le (by linarith [h.H_nn, h.width, abs_nonneg d]) fun s hs => by
      linarith only [h.lower_all (s+d), h.left hs]
  exact _root_.abs_le.mpr ⟨by rw [h.restrict]; linarith only [h.lo], by linarith⟩

variable {d' : ℝ} {f' raw' : ℝ → ℝ} (h' : CoversScan H α R d' e f' raw')
include h'

private lemma lip_one {k : ℝ}
    (lip : ∀ s ∈ Icc (-H) (2*H), raw' (s-d') - raw (s-d) ≤ k) :
    scanOn (-R) R α raw + d - (scanOn (-R) R α raw' + d') ≤ k/α := by
  rw [h.restrict, h'.restrict]
  refine sub_le_iff_le_add.mpr <| scanOn_le (by linarith [h.H_nn]) fun s hs => ?_
  have t := (div_le_div_iff_of_pos_right h.positive).mpr (lip s hs)
  rw [sub_div] at t
  linarith only [t, le_scanOn h.positive h'.bounded' hs]

lemma lip {k : ℝ}
    (hv : ∀ s ∈ Icc (-H) (2*H), |raw (s-d) - raw' (s-d')| ≤ k) :
    |scanOn (-R) R α raw + d - (scanOn (-R) R α raw' + d')| ≤ k/α :=
  abs_sub_le_iff.mpr ⟨h.lip_one h' fun s hs => (abs_sub_le_iff.mp (hv s hs)).2,
    h'.lip_one h fun s hs => (abs_sub_le_iff.mp (hv s hs)).1⟩

end CoversScan
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
