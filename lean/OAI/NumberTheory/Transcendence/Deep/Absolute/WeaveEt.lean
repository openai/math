module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Weave
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPTrunc

/-! Period coefficients and their operations for the p-adic comparison. -/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped MonoidalCategory TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep

open Arith.Local AlgebraicGeometry

lemma ATower.BiHom.rat_eq_tensorPair {p : ℕ} [Fact p.Prime] {A B C : ATower p}
    (f : A.BiHom B C) :
    f.rat = tensorPair ℚ_[p] f.lim := by
  ext
  simp

namespace PP

variable {p : ℕ} [Fact p.Prime]
  {X Y : Cell (SchFT (Qpbar p))} {i j k : ℤ}

lemma crossET_eq (h : i+j=k) :
    Cell.crossET p h (A := X) (B := Y) =
      tensorPair ℚ_[p] (Cell.crossETZ p h) :=
  ATower.BiHom.rat_eq_tensorPair _

lemma pay_cross {L : ℕ∞} (h : i+j=k)
    (x : PC p L ⊗[ℤ_[p]] X.ETZ p i) (y : PC p L ⊗[ℤ_[p]] Y.ETZ p j) :
    pay L (tensorPair _ (Cell.crossETZ p h) x y) =
      tensorPair _ (Cell.crossET p h) (pay L x) (pay L y) := by
  rw [crossET_eq]
  exact tensorUp_tensorPair ..

def pushPC {L K N M : ℕ∞} (h : K ≤ L) (e : M ≤ N) (g : GQp p) :
    PC p L N →ₐ[ℤ_[p]] PC p K M :=
  (PD.lowerAlg h e).comp (PD.mapAlg p L N (onInt g))

end PP
namespace Weave

open PP

abbrev periodsZ (p : ℕ) [Fact p.Prime] : Fam p :=
  fun L X i => AddCommGrpCat.of (PC p L ⊗[ℤ_[p]] X.ETZ p i)

abbrev periods (p : ℕ) [Fact p.Prime] : Fam p :=
  fun L X i => AddCommGrpCat.of (TC p L ⊗[ℚ_[p]] X.ET p i)

variable (p : ℕ) [Fact p.Prime]

abbrev periodsZOps : Ops (periodsZ p) where
  res h g f := (tensorCoeff (pushPC h (by rfl) g)).toAddMonoidHom.comp
    ((f.pullETZ p _).baseChange _).toAddMonoidHom
  shift {_ X} _ _ _ h :=
    ((X.shiftETZX (SFT.forget _) p h).toLinearMap.baseChange _).toAddMonoidHom
  cross h := Et.toBiAdd (tensorPair _ (Cell.crossETZ p h))

abbrev periodsOps : Ops (periods p) where
  res h g f := (tensorCoeff (BT.lower h)).toAddMonoidHom.comp
    ((tensorCoeff (BT.map p _ (galInt g))).toAddMonoidHom.comp
      ((f.pullET p _).baseChange _).toAddMonoidHom)
  shift {_ X} _ _ _ h :=
    ((X.shiftETX (SFT.forget _) p h).toLinearMap.baseChange _).toAddMonoidHom
  cross h := Et.toBiAdd (tensorPair _ (Cell.crossET p h))

lemma pay_morph : Morph (periodsZOps p) (periodsOps p)
    (fun L _ _ => (pay L).toAddMonoidHom) where
  res h g f x := by
    change pay _ (tensorCoeff (pushPC h _ g) _) = _
    rw [pushPC, tensorCoeff_comp, pay_lower]
    exact congrArg (tensorCoeff (BT.lower h)) (pay_along g f x)
  shift h x := pay_shift h x
  cross h x y := pay_cross h x y

lemma periods_bijective (L X i) (n : ℕ) :
    Function.Bijective fun y : periods p L X i => p ^ n • y := by
  change Function.Bijective fun y : TC p L ⊗[ℚ_[p]] X.ET p i => p ^ n • y
  simp_rw [← Nat.cast_smul_eq_nsmul ℚ_[p]]
  exact (isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))).smul_bijective

end Weave
end OAI.NumberTheory.Transcendence.Deep
