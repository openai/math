module

public import OAI.NumberTheory.Langlands.ULPlan.Tensor
public import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
public import OAI.NumberTheory.Langlands.TensorMeasured

/-! # Tensor on the ranked (bounded-length) ultralimit -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter
open scoped Ac ENNReal Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]

namespace ULPlan

variable (P : ULPlan U C)

variable [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]
variable [P.full.MulClosed] [P.FiniteMass]
variable [Serre.Available.{max u v}]

variable (h : P.Transfers (fun i => len (C i)) (len P.cat))
include h

theorem len_q_tensor (X Y : P.Seq) :
    len P.cat (P.q (X ⊗ₒ Y)) = len P.cat (P.q X) * len P.cat (P.q Y) := by
  apply tendsto_nhds_unique (h (P.q (X ⊗ₒ Y)))
  refine ((h (P.q X)).mul (h (P.q Y))).congr' (Eventually.of_forall fun i => ?_)
  exact (len_tObj ((P.q X).rep i) ((P.q Y).rep i)).symm

theorem monoidal_of_tensorMeasured : P.Monoidal := by
  have z (X : P.Seq) : P.negligible.null X ↔ len P.cat (P.q X) = 0 := by
    change elen P.cat (P.q X) = 0 ↔ _
    rw [P.len_eq, ENNReal.toReal_eq_zero_iff]
    simp [P.elen_ne_top]
  constructor
  apply P.quo.monoidal_of_exact
  intro X Y hy
  rw [z, P.len_q_tensor h, (z Y).mp hy, mul_zero]

theorem tensorMeasured [P.full.UnitClosed] [P.Monoidal] : TensorMeasured P.cat where
  len_tObj X Y := P.len_q_tensor h (P.repr X) (P.repr Y)
  len_tUnit' := by
    apply tendsto_nhds_unique (h (tUnit P.cat))
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => (len_tUnit (C i)).symm)

end ULPlan

namespace UFrame

variable (U C)

section

variable [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]

instance : (U.ranked C).full.MulClosed where
  mul := by
    rintro X Y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a*b, ?_⟩
    filter_upwards [ha, hb] with i hx hy
    refine (len_tObj (X i) (Y i)).le.trans ?_
    exact mul_le_mul hx hy ((len _).nonneg _) (((len _).nonneg _).trans hx)

instance : (U.ranked C).full.UnitClosed :=
  ⟨⟨1, Eventually.of_forall fun i => (len_tUnit (C i)).le⟩⟩

variable [Serre.Available.{max u v}]

instance : (U.ranked C).Monoidal :=
  (U.ranked C).monoidal_of_tensorMeasured (U.ranked_transfers C)

instance : TensorMeasured (U.ranked C).cat :=
  (U.ranked C).tensorMeasured (U.ranked_transfers C)

end

variable [Serre.Available.{max u v}]

instance [∀ i, AllLengths (C i)] : AllLengths (U.ranked C).cat where
  exists_len r hr := by
    choose x hx using fun i : I => AllLengths.exists_len (C := C i) r hr
    let X := (U.ranked C).obj x ⟨r, Eventually.of_forall fun i => (hx i).le⟩
    exact ⟨X, tendsto_nhds_unique (U.ranked_transfers C X)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hx i).symm))⟩

end UFrame

end OAI.NumberTheory.Langlands
