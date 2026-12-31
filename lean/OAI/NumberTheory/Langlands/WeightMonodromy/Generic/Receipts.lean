module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Runway
public import OAI.NumberTheory.Langlands.Tile.Cross
import OAI.ArithmeticGeometry.Langlands.Word.Card
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Finite receipts

Facts about prefix addition to the invoiced point and its pairing against
a peek. Here the invoice is an erasure with the shifted column.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open ArithmeticGeometry.Langlands


open Tile Word Real _root_.Filter
open scoped Topology

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Stock F E K}

namespace Canvas

open Combinatorics.Langlands

variable (c : Canvas s) (g h : AbsGal F)

abbrev wide := word s.c c.num.yn
abbrev thin := word s.c c.cyc.yn
abbrev data := Inkpot K c.n s.R.ι
def invoice : BookPoint c.data :=
  (c.thin.erase Unit (s.shift c.n g h)).negPoint
abbrev peek := c.wide.peek Unit (redVec c.n (s.R.row h))

def sub : Reading c.data :=
  c.wide.through ((word s.c c.le).erase Unit (c.wide.top ∘ s.shift c.n g h))

variable {X : Type} [MetricSpace X] [Zero X] [CAT0Cone X] (B : Book c.data X)

theorem invoice_add :
    coneAdd (B (c.invoice g h)) (B (c.wide.pre Unit s.R.ι).point) =
      B (c.sub g h).point :=
  erase_add_deeper c.thin B c.wide (word s.c c.le) (reduce_reduce c.le c.num.yn)
    (fun _ => s.c.reduce_red c.num.yn _) ((s.shift_primitive c.n g h).map _)

theorem invoice_bal :
    pairing (B (c.invoice g h)) (B (c.wide.pre Unit s.R.ι).point)
      + pairing (B (c.invoice g h)) (B (.const (-1))) = 0 := by
  have eq : pairing (B (c.invoice g h)) (B (c.wide.pre Unit s.R.ι).point) =
      pairing (B (c.invoice g h)) (B (.const 1)) :=
    (B.pairing_of_add_le (c.invoice_add g h B) (c.wide.through_le_pre _)).trans
      (B.pairing_neg_full _).symm
  rw [eq]
  exact (B.parallel_const 1 _).eq

omit [CAT0Cone X] in
theorem sub_peek :
    pairing (B (c.sub g h).point) (B (c.peek h).point) = 0 :=
  B.pairing_indep ((c.wide.peek_indep Unit ((s.R.primitive_row c.n h).map _)).symm.mono
    (c.wide.through_le_pre _) le_rfl)

def effort := digitLoss c.data + (c.thin.loss + c.wide.loss)
def noise := c.effort + Real.sqrt (c.effort * log (Nat.card (Word K c.cyc.y)))

theorem charge {C : ℝ} (cross : Cross.{0} C) (sp : B.Sparse) :
    |pairing (B (c.invoice g h)) (B (c.peek h).point)
      + B.rate * s.bill c.num c.cyc g h| ≤ C * B.rate * c.noise := by
  simpa only [Nat.card_unique,Nat.cast_one,mul_one,one_mul] using! cross B c.thin c.wide sp ((s.shift_primitive c.n g h).map _)
    (s.R.primitive_row c.n h)

private theorem dim :
    Nat.card c.data = (resChar K).val ^
      ((c.n * absDegree K) * Nat.card s.R.ι) := by
  unfold data Inkpot
  rw [Nat.card_fun,Nat.card_fun,show Nat.card Unit = 1 from Nat.card_unique,pow_one,
    Nat.card_eq_fintype_card (α:=Word K c.n),Word.card,pow_mul _ (_ * _)]

theorem pos : 0 ≤ c.effort :=
  add_nonneg (zero_le_one.trans (one_le_digitLoss _)) (add_nonneg
    c.thin.loss_nonneg c.wide.loss_nonneg)

theorem effort_le :
    c.effort ≤
      1 + log (1 + (c.n * absDegree K * Nat.card s.R.ι : ℝ) * log (resChar K).val)
      + log (resChar K).val + (log s.c.carry + log s.c.carry) := by
  rw [effort,digitLoss,matchLoss,c.dim,Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_mul]
  refine add_le_add (add_le_add le_rfl (log_digitMax_le (log_pos (resChar_real_gt K)).le
    (fun q h d => ?_))) (add_le_add (word_loss_le s.c _) (word_loss_le s.c _))
  rw [c.dim] at d
  have eq := (Nat.prime_dvd_prime_iff_eq h (resChar K).property).mp (h.dvd_of_dvd_pow d)
  exact le_of_eq (by rw [eq])

end Canvas

namespace Lab

open Analysis.Langlands

variable (l : Lab s)

theorem effort_small :
    Infinitesimal (U.cls fun j => (l.can j).effort / (l.p j).T) := by
  growth [Eventually.of_forall (f:=U.f) (fun j => (l.can j).pos),
    Eventually.of_forall (f:=U.f) (fun j => (l.can j).effort_le),
    Eventually.of_forall (f:=U.f) (fun j => (l.can j).cost),
    resChar_real_gt K,l.rush.T]

def margin (C : ℝ) (j : ℕ) :=
  (s.C + C * (l.can j).noise) / (l.p j).T

theorem margin_small (C : ℝ) : Tendsto (l.margin C) U.f (𝓝 0) := by
  apply U.infinitesimal_cls_iff.mp
  have h : ∀ᶠ j in U.f, (((l.can j).cyc.y : ℕ):ℝ) ≤ s.C * (l.p j).T :=
    Eventually.of_forall fun j =>
      (Nat.cast_le.mpr (l.can j).cyc.yn).trans (l.can j).cost
  change Infinitesimal (U.cls (fun j => l.margin C j))
  simp only [margin,Canvas.noise,log_card_word]
  growth [l.effort_small,h,l.rush.T]

end Lab

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
