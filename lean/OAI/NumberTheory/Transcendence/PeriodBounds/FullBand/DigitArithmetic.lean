module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Transfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RegionOp

/-!
# Macroscopic digit arithmetic

*Arithmetic estimates* E8 and *p-adic Schanuel*. Smith squeeze, valid for any prime radix.
Following these drafts;

`D` and squared distances in additive units. Even if these units are
unbounded, comparisons imply those in the extended reals, so also
for distances (nonnegative square roots).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates
open scoped Alphabet

@[simps]
def Region.widen (J : Region) (p : ℕ) : Region where
  lo := J.lo - p
  hi := J.hi + p
  le := by have := J.le; omega

lemma Region.le_widen (J : Region) (p : ℕ) : J ≤ J.widen p := by
  simp [Region.le_iff]

section

variable [Digit] {I : Type} [Fintype I] [DecidableEq I]

/-- Matrix denominators divide q. -/
def integralAfter (q : ℕ) (g : Matrix I I ℝ) :=
  ∃ m : Matrix I I ℤ, m.map Int.cast = (q : ℝ) • g

structure Margin (g : Matrix I I ℝ) (p : ℕ) : Prop where
  unit : IsUnit g
  left : integralAfter (Digit.val ^ p) g
  right : integralAfter (Digit.val ^ p) g⁻¹

lemma Margin.inv {g : Matrix I I ℝ} {p} (h : Margin g p) : Margin g⁻¹ p where
  unit := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h.unit).inv
  left := h.right
  right := by
    rw [Matrix.nonsing_inv_nonsing_inv g ((Matrix.isUnit_iff_isUnit_det _).mp h.unit)]
    exact h.left

end

namespace FullBand

section

variable [Digit] {α : Type}

class Arithmetic (I : Type) [Fintype I] [DecidableEq I] : Prop where
  factorization {g : Matrix I I ℝ} {p} : Margin g p →
    ∃ (a b : Matrix I I ℤ) (d : I → ℤ),
      IsUnit a.det ∧ IsUnit b.det ∧ (∀ i, |d i| ≤ p) ∧
      g = a.map Int.cast * Matrix.diagonal (fun i => tick (d i)) * b.map Int.cast
  factor_dvd {g : Matrix I I ℝ} {p} : Margin g p →
    ∀ (m : Matrix I I ℤ), m.map Int.cast = ((Digit.val : ℝ) ^ p) • g →
    ∀ (a b : Matrix I I ℤ) (r : I → ℤ), IsUnit a.det → IsUnit b.det →
    m = a * Matrix.diagonal r * b →
    ∀ i, r i ∣ (Digit.val : ℤ) ^ (2 * p)

def fullAut {I : Type} [Fintype I] [DecidableEq I] (g : α → Matrix I I ℤ)
    (h : ∀ i, IsUnit (g i).det) (p : α × ℕ) :
    FullLabels I p ≃+ FullLabels I p :=
  (Region.radius p.2).aut (h p.1)

variable [Arena.Facts]

class DigitRules (B : Batch α) (t : Therm) (I : Type) [Fintype I] [DecidableEq I] : Prop where
  onBand_int (a : FullBand B t I) (J) (g : α → Matrix I I ℤ) (h : ∀ i, IsUnit (g i).det) :
    (a.act (fun i => (g i).map Int.cast)).onBand J =
      (a.onBand J).relabel (fun i => ((J i).aut (h i)).toEquiv)
  fullIn_int (a : FullBand B t I) (u) (g : α → Matrix I I ℤ) (h : ∀ i, IsUnit (g i).det) :
    (a.act (fun i => (g i).map Int.cast)).fullIn u =
      (a.fullIn u).relabel (fun p => (fullAut g h p).toEquiv)

  restrict_slide (a : FullBand B t I) (J : α → DigitBand I) (d : α → I → ℤ) :
    (a.act (fun i => Matrix.diagonal (fun j => tick (d i j)))).restrict
      (fun i => (J i).shift (d i)) =
      (a.restrict J).relabel (fun i => ((J i).slide (d i)).toEquiv)

  smith_D {g : α → Matrix I I ℝ} {p : α → ℕ} : (∀ᶠ i in B.U, Margin (g i) (p i)) →
    ∀ (a b : FullBand B t I) (J),
      ((a.act g).onBand J).D ((b.act g).onBand J) ≤
        (a.onBand (fun i => (J i).widen (p i))).D (b.onBand (fun i => (J i).widen (p i)))

  smith_sq {g : α → Matrix I I ℝ} {p : α → ℕ} : (∀ᶠ i in B.U, Margin (g i) (p i)) →
    ∀ (a b : FullBand B t I) (J),
      ((a.act g).onBand J).sq ((b.act g).onBand J) ≤
        (a.onBand (fun i => (J i).widen (p i))).sq (b.onBand (fun i => (J i).widen (p i)))

end

class Numeric : Prop extends Core where
  arithmetic [Digit] (I : Type) [Fintype I] [DecidableEq I] : Arithmetic I
  rules [Digit] {α : Type} (B : Batch α) [B.VanishingBatch] (t : Therm)
    (I : Type) [Fintype I] [DecidableEq I] : DigitRules B t I

attribute [instance] Numeric.arithmetic Numeric.rules
export Arithmetic (factorization factor_dvd)
export DigitRules (onBand_int fullIn_int restrict_slide smith_D smith_sq)

variable [Digit] [Numeric] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}
  {I : Type} [Fintype I] [DecidableEq I]

lemma full_int (a : FullBand B t I) (g : α → Matrix I I ℤ) (h : ∀ i, IsUnit (g i).det) :
    (a.act (fun i => (g i).map Int.cast)).full =
      a.full.relabel (fun p => (fullAut g h p).toEquiv) := by
  simpa only [fullIn_default] using fullIn_int a default g h

variable {g : α → Matrix I I ℝ} {p : α → ℕ} (h : ∀ᶠ i in B.U, Margin (g i) (p i))
include h

lemma D_act_onBand_le (a b : FullBand B t I) (J) :
    (a.onBand J).D (b.onBand J) ≤
      ((a.act g).onBand (fun i => (J i).widen (p i))).D
        ((b.act g).onBand (fun i => (J i).widen (p i))) := by
  simpa only [inv_act_cancel (h.mono fun _ hi => hi.unit)] using
    smith_D (g := g⁻¹) (p := p) (h.mono fun _ hi => hi.inv) (a.act g) (b.act g) J

lemma sq_act_onBand_le (a b : FullBand B t I) (J) :
    (a.onBand J).sq (b.onBand J) ≤
      ((a.act g).onBand (fun i => (J i).widen (p i))).sq
        ((b.act g).onBand (fun i => (J i).widen (p i))) := by
  simpa only [inv_act_cancel (h.mono fun _ hi => hi.unit)] using
    smith_sq (g := g⁻¹) (p := p) (h.mono fun _ hi => hi.inv) (a.act g) (b.act g) J

end FullBand

end OAI.NumberTheory.Transcendence.PeriodBounds
