module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.CayleyBasis
public import OAI.NumberTheory.Transcendence.Schanuel.Return.GaussianGL
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Coordinates
public import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Extremal

/-!
# Finite elliptic theta transport

The two initial labels use opposite signs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed

open Circuit Return
open scoped MatrixGroups

abbrev LinePair (n : ℕ) := Line n × Line n

abbrev PairBus (n : ℕ) := ComplexDigits n (Unit ⊕ Unit)

/-- Repack two wires on a bus. -/
def pairEquiv (n : ℕ) : LinePair n ≃ PairBus n :=
  (Equiv.prodCongr (ComplexDigits.unit n).toEquiv.symm (ComplexDigits.unit n).toEquiv.symm).trans
    (ComplexDigits.binary n Unit Unit).toEquiv.symm

/--
Finite setup for elliptic theta estimates.
`k` is thermal scale, `n` total digits (`lo` low plus `hi` high).
`m` is a cost tolerance; for applications `m` will be
small compared with `√(log k)`.
-/
structure ThetaScale (C₀ : ℝ) where
  A : StateSpace
  k : ℝ
  T : MatrixAction A k C₀
  n : ℕ
  lo : ℕ
  hi : ℕ
  split : n = lo + hi
  H : ℝ
  Y : ℝ
  m : ℝ
  lk : k ≤ 2 ^ lo
  kH : 8 * k ≤ H
  kY : k ≤ Y
  m₁ : 1 ≤ m
  mR : m ≤ √(Real.log k)

namespace ThetaScale

variable {C₀ : ℝ} (F : ThetaScale C₀)

def R : ℝ := √(Real.log F.k)

/-- Error scale after midpoint argument. -/
def loss : ℝ := √(F.m * F.R)

def Room (C : ℝ) : Prop := C * (F.Y + F.n) ≤ F.k * F.m

lemma k₁ : 1 ≤ F.k := F.T.one_le_k
lemma k₀ : 0 < F.k := by linarith [F.k₁]
lemma Y₀ : 0 < F.Y := F.k₀.trans_le F.kY
lemma m₀ : 0 < F.m := by linarith [F.m₁]
lemma m_le : F.m ≤ F.R := F.mR
lemma R₁ : 1 ≤ F.R := F.m₁.trans F.m_le
lemma R₀ : 0 < F.R := by linarith [F.R₁]
lemma R_sq : F.R ^ 2 = Real.log F.k := Real.sq_sqrt (Real.log_nonneg F.k₁)
lemma R_le_k : F.R ≤ F.k :=
  (le_self_pow₀ F.R₁ (by decide : 2 ≠ 0)).trans (by
    rw [F.R_sq]
    linarith [Real.log_le_sub_one_of_pos F.k₀])
lemma m_loss : F.m ≤ F.loss := Real.le_sqrt_of_sq_le (by
  rw [sq]; exact mul_le_mul_of_nonneg_left F.m_le F.m₀.le)
lemma loss₁ : 1 ≤ F.loss := F.m₁.trans F.m_loss
lemma loss₀ : 0 < F.loss := by linarith [F.loss₁]
lemma loss_sq : F.loss ^ 2 = F.m * F.R := Real.sq_sqrt (mul_nonneg F.m₀.le F.R₀.le)
lemma loss_le : F.loss ≤ F.R := Real.sqrt_le_iff.mpr
  ⟨F.R₀.le, by rw [sq]; exact mul_le_mul_of_nonneg_right F.m_le F.R₀.le⟩

lemma Room.mono {F : ThetaScale C₀} {C D} (h : F.Room D) (hd : C ≤ D) : F.Room C :=
  (mul_le_mul_of_nonneg_right hd (add_nonneg F.Y₀.le (Nat.cast_nonneg _))).trans h

lemma Room.m {F : ThetaScale C₀} {C} (h : F.Room C) : C ≤ F.m := by
  rcases le_total C 0 with hc|hc
  · exact hc.trans F.m₀.le
  apply le_of_mul_le_mul_right ?_ F.k₀
  rw [mul_comm F.m]
  exact (mul_le_mul_of_nonneg_left (F.kY.trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _))) hc).trans h

def spark (s : Bool) : F.A (Line F.n) := F.T.spark s F.lo F.hi F.split

/-- The pair of activation sparks (minus, plus). -/
def seed : F.A (PairBus F.n) :=
  run (pairEquiv _) (F.spark false ⊠ F.spark true)

end ThetaScale

/-- Finite transport of the activation pair. -/
def ThetaTransport : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ →
  ∀ S : Set SL(2, ℤ), S.Finite →
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ F : ThetaScale C₀, F.Room C →
      ∃ f : CompactRegion → F.A (PairBus F.n),
        dist F.seed (f regionI) ≤ C * F.loss ∧
        ∀ {ε a b p}, TileReturn S F.H F.Y ε a b p →
          dist (p.run (fun g => run (spin F.n Unit (cayley g))) (f a)) (f b)
            ≤ C * (F.loss + ε * F.R)
