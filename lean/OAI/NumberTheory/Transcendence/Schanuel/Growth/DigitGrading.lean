module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.DiscOperations
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Grading

/-!
# Low and high digit gradings on discs
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open scoped Alphabet
open Growth Register

variable {ι : Type*} [StateSpace.Facts] {B : ScaledFamily ι}
variable {n m : ι → ℕ} {α : Type} [Finite α]

variable {K : Type*} [TopologicalSpace K] {x : (ι → K) → LimitState B (fun i => ComplexDigits (n i) α)}
variable {y : (ι → ClosedUnitDisc) → LimitState B (fun i => ComplexDigits (n i) α)}

theorem Growth.HasContinuousRep.lowBits (hx : HasContinuousRep x) (h : m ≤ n) :
    HasContinuousRep (fun z => Register.lowBits m (x z)) := by
  simp_rw [lowBits_grade h]
  exact hx.gradeQuotient (tile_bitsChart _)

theorem Growth.SuperDisc.lowBits (hy : SuperDisc y) (h : m ≤ n) :
    SuperDisc (fun z => Register.lowBits m (y z)) := by
  simp_rw [lowBits_grade h]
  exact hy.gradeQuotient (tile_bitsChart _)

theorem Growth.Disc.lowBits (hy : Disc y) (h : m ≤ n)
    {a : RealGerm B.U} (hl : ∀ z, (Register.lowBits m (y z)).length = a) :
    Disc (fun z => Register.lowBits m (y z)) :=
  (hy.superDisc.lowBits h).disc hl

theorem Register.discContraction_lowBits (h : m ≤ n) :
    DiscContraction (fun a : LimitState B (fun i => ComplexDigits (n i) α) => lowBits m a) := by
  simp_rw [lowBits_grade h]
  exact (tile_bitsChart _).discContraction_gradeQuotient

theorem Growth.HasContinuousRep.highBits (hx : HasContinuousRep x) (h : m ≤ n) :
    HasContinuousRep (fun z => Register.highBits m (x z)) := by
  simp_rw [highBits_grade h]
  exact hx.gradeKernel (tile_bitsChart _)

theorem Growth.SubDisc.highBits (hy : SubDisc y) (h : m ≤ n) :
    SubDisc (fun z => Register.highBits m (y z)) := by
  simp_rw [highBits_grade h]
  exact hy.gradeKernel (tile_bitsChart _)

theorem Growth.Disc.highBits (hy : Disc y) (h : m ≤ n)
    {a : RealGerm B.U} (hl : ∀ z, (Register.highBits m (y z)).length = a) :
    Disc (fun z => Register.highBits m (y z)) :=
  (hy.subDisc.highBits h).disc hl

theorem Register.discContraction_highBits (h : m ≤ n) :
    DiscContraction (fun a : LimitState B (fun i => ComplexDigits (n i) α) => highBits m a) := by
  simp_rw [highBits_grade h]
  exact (tile_bitsChart _).discContraction_gradeKernel
