module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ModelData


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Filter Topology

variable {ι : Type}

/-- Row of registers with a given alphabet. -/
def rowReg (l : ι → ℕ) (X : Type) [Finite X] [Nonempty X] : Reg ι :=
  letI := Fintype.ofFinite X
  letI := Classical.typeDecidableEq X
  Reg.mkOf (fun i => Fin (l i) → X)

/-- Number of sites with cloud-size function `B`, replica exponent `n`. -/
abbrev pageLen (B : ι → ℕ) (n : ℕ) (i : ι) := 2 ^ n * B i

abbrev pageReg (B : ι → ℕ) (n : ℕ) (X : Type) [Finite X] [Nonempty X] :=
  rowReg (pageLen B n) X

section
variable (l B : ι → ℕ) (X Y : Type) [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

lemma card_rowReg (i : ι) :
    Fintype.card (rowReg l X i) = Nat.card X ^ (l i) := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (Fin (l i) → X) = _
  rw [Nat.card_fun, Nat.card_fin]

lemma rowReg_ext (i : ι) (x y : rowReg l X i) (h : ∀ j, x j = y j) : x = y := funext h

def rowMap {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (e : X ≃ Y) (i : ι) : rowReg l X i ≃ rowReg l Y i where
  toFun x j := e (x j)
  invFun y j := e.symm (y j)
  left_inv _ := funext fun _ => e.symm_apply_apply _
  right_inv _ := funext fun _ => e.apply_symm_apply _

def rowZip (i : ι) : rowReg l X i × rowReg l Y i ≃ rowReg l (X × Y) i :=
  (Equiv.arrowProdEquivProdArrow (Fin (l i)) (fun _ => X) (fun _ => Y)).symm

def rowNil (i : ι) : Unit ≃ rowReg l Unit i where
  toFun _ _ := ()
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := rfl

def pageDouble (n : ℕ) (i : ι) :
    Fin (pageLen B n i) ⊕ Fin (pageLen B n i) ≃ Fin (pageLen B (n + 1) i) :=
  finSumFinEquiv.trans (finCongr (by unfold pageLen; rw [pow_succ', mul_assoc, two_mul]))

def pageNext (B : ι → ℕ) (n : ℕ) (X : Type) [Finite X] [Nonempty X] (i : ι) :
    pageReg B n X i × pageReg B n X i ≃ pageReg B (n + 1) X i :=
  (Equiv.sumArrowEquivProdArrow _ _ X).symm.trans
    (Equiv.arrowCongr (pageDouble B n i) (.refl _))

end

/-- Inputs in the archimedean model at fixed k. The first limit has index `ι`;
the next has index `J` and the bottom temperature tends to minus infinity
as `M` tends to infinity. -/
structure ThermalInput where
  ι : Type
  b : ChargeScale ι
  side : ι → Side
  price : ∀ i, ValuationType.arch.Price (b.t i)
  B : ι → ℕ
  b_pos (i) : 0 < B i
  step (i) : b.step i = (√(B i : ℝ))⁻¹
  k : ℝ
  k_one : 1 ≤ k
  J : Type
  u : Ultrafilter J
  M : J → ℝ
  tendsto : Tendsto M u atTop
  lower : ∃ c : ℝ, ∀ i, b.step i ≤ c * b.t i

namespace ThermalInput

variable (F : ThermalInput)

abbrev C := PriceSystem.arch F.b F.side F.price

abbrev page (n : ℕ) (X : Type) [Finite X] [Nonempty X] :=
  (pageReg F.B n X).safe F.C.mood

lemma k_pos : 0 < F.k := lt_of_lt_of_le zero_lt_one F.k_one

end ThermalInput

end OAI.NumberTheory.Transcendence.PeriodBounds
