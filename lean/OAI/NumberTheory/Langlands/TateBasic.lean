module

public import OAI.NumberTheory.Langlands.FRep.ResBasic
public import OAI.NumberTheory.Langlands.GeoTate
public import OAI.ArithmeticGeometry.Langlands.CycloRes
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure

import Mathlib.Topology.Algebra.Algebra

/-!
# Tate twist calculus
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

variable (K : Type) [Field K] {L : Type} [Field L] (p : ℕ) [Fact p.Prime]

section
variable (E : Type) [Field E] [Algebra ℚ_[p] E]

@[simp] theorem cycloPowOver_zero : cycloPowOver K p E 0 = 1 := by
  ext; simp [cycloPowOver_apply]

theorem cycloPowOver_add (a b : ℤ) :
    cycloPowOver K p E (a + b) = cycloPowOver K p E a * cycloPowOver K p E b := by
  ext g
  simp [cycloPowOver_apply', zpow_add₀, cycloQ_ne_zero]

theorem cycloPowOver_neg (a : ℤ) :
    cycloPowOver K p E (-a) = FRep.invChar (cycloPowOver K p E a) := by
  ext g
  change _ = cycloPowOver K p E a g⁻¹
  simp [cycloPowOver_apply']

theorem continuous_cycloPowOver [TopologicalSpace E] (ha : Continuous (algebraMap ℚ_[p] E))
    (a : ℤ) : Continuous (cycloPowOver K p E a) := by
  have h : Continuous (fun g => cycloQ K p g ^ a) :=
    (cycloQ K p).continuous.zpow₀ a (fun g => .inl (cycloQ_ne_zero p g))
  exact (ha.comp h).congr (fun g => map_zpow₀ ..)

variable {K} [CharZero K] [CharZero L]

@[simp] theorem cycloPowOver_galMap (a : ℤ) (f : ClosureHom K L) (g : AbsGal L) :
    cycloPowOver K p E a (f.galMap g) = cycloPowOver L p E a g := by
  simp [cycloPowOver_apply']

end

theorem continuous_cycloPow (a : ℤ) : Continuous (cycloPow K p a) :=
  continuous_cycloPowOver _ _ _ (continuous_algebraMap _ _) a

namespace FRep

theorem isContinuous_tateLine (a : ℤ) : (tateLine K p a).IsContinuous :=
  (isContinuous_line_iff _).mpr (continuous_cycloPow ..)

@[simp] theorem tateLine_zero : tateLine K p 0 = 1 := by
  simp [tateLine, cycloPow, line_one]

@[simp] theorem dim_tateLine (a : ℤ) : (tateLine K p a).dim = 1 := dim_line _

theorem tateLine_tensor (a b : ℤ) :
    ((tateLine K p a).tensor (tateLine K p b)).Iso (tateLine K p (a + b)) := by
  unfold tateLine cycloPow
  rw [cycloPowOver_add]
  exact line_tensor_line ..

theorem dual_tateLine (a : ℤ) : (tateLine K p a).dual.Iso (tateLine K p (-a)) := by
  unfold tateLine cycloPow
  rw [cycloPowOver_neg]
  exact dual_line _

variable {K p} (X : FRep (QpBar p) (AbsGal K))

theorem tensor_tateLine (a : ℤ) : (X.tensor (tateLine K p a)).Iso (X.tate a) :=
  tensor_line ..

@[simp] theorem tate_zero : X.tate 0 = X := by
  simp [tate, cycloPow, twist_one]

@[simp] theorem dim_tate (a : ℤ) : (X.tate a).dim = X.dim := rfl

@[simp] theorem tate_tate (a b : ℤ) : (X.tate a).tate b = X.tate (a + b) := by
  unfold tate cycloPow
  rw [twist_twist, add_comm, cycloPowOver_add]

theorem dual_tate (a : ℤ) : (X.tate a).dual = X.dual.tate (-a) := by
  unfold tate cycloPow
  rw [dual_twist, cycloPowOver_neg]

theorem Iso.tate {X Y : FRep (QpBar p) (AbsGal K)} (e : X.Iso Y) (a : ℤ) :
    (X.tate a).Iso (Y.tate a) := e.twist _

theorem IsContinuous.tate {X : FRep (QpBar p) (AbsGal K)} (h : X.IsContinuous) (a : ℤ) :
    (X.tate a).IsContinuous := h.twist _ (continuous_cycloPow ..)

variable [CharZero K] [CharZero L]

theorem galRes_tate (a : ℤ) (f : ClosureHom K L) :
    (X.tate a).galRes f = (X.galRes f).tate a := by
  have : (cycloPow K p a).comp f.galMap.toMonoidHom = cycloPow L p a :=
    MonoidHom.ext (cycloPowOver_galMap p _ a f)
  rw [galRes, galRes, tate, comp_twist, this]
  rfl

variable (p)

theorem galRes_tateLine (a : ℤ) (f : ClosureHom K L) :
    (tateLine K p a).galRes f = tateLine L p a :=
  galRes_tate (1 : FRep _ _) a f

end FRep
end OAI.NumberTheory.Langlands
