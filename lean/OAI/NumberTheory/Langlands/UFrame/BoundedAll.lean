module

public import OAI.NumberTheory.Langlands.ULPlan.Subsystem
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Everywhere bounded families

Equivalent to bounded along U by the subsystem criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter
open scoped Ac ENNReal Topology

universe u v

variable {I : Type u} (U : UFrame I) {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (ℓ : ∀ i, Length (C i) ℝ≥0∞)

/-- Limit plan: sequences of uniformly bounded weight everywhere. -/
@[instance_reducible]
def boundedAll : ULPlan U C where
  weight := ℓ
  ok X := ∃ b, b ≠ ⊤ ∧ ∀ i, ℓ i (X i) ≤ b
  ok_zero := ⟨0, by simp⟩
  ok_bip := by
    rintro X Y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a+b, ENNReal.add_ne_top.mpr ⟨ha, hb⟩, fun i => ?_⟩
    rw [Length.bip]
    exact add_le_add (hx i) (hy i)
  ok_monic := by
    rintro X Y f hf ⟨a, ha, h⟩
    exact ⟨a, ha, fun i => ((ℓ i).monic_le (hf i)).trans (h i)⟩
  ok_epic := by
    rintro X Y f hf ⟨a, ha, h⟩
    exact ⟨a, ha, fun i => ((ℓ i).epic_le (hf i)).trans (h i)⟩

theorem boundedAll_subsystem :
    (U.boundedAll ℓ).Subsystem (U.bounded ℓ) where
  weight _ := rfl
  incl := by
    rintro x ⟨b, hb, h⟩
    exact ⟨b, hb, Eventually.of_forall h⟩
  enough := by
    classical
    rintro y ⟨b, hb, h⟩
    refine ⟨fun i => if ℓ i (y i) ≤ b then y i else 0, ⟨b, hb, fun i => ?_⟩, ?_⟩
    · beta_reduce
      split
      · assumption
      · simp
    · exact h.mono fun _ hi => ite_eq_left hi

instance boundedAll_finiteMass : (U.boundedAll ℓ).FiniteMass :=
  ⟨fun _ h => (U.bounded ℓ).mass_ne_top ((U.boundedAll_subsystem ℓ).incl _ h)⟩

variable (C) [∀ i, Measured (C i)]

@[instance_reducible]
def rankedAll : ULPlan U C :=
  U.boundedAll fun i => (len (C i)).en

theorem rankedAll_subsystem :
    (U.rankedAll C).Subsystem (U.ranked C) := by
  let m i := (len (C i)).en
  have s := U.boundedAll_subsystem m
  have e x : (U.ranked C).ok x ↔ (U.bounded m).ok x :=
    (U.ranked_ok_iff C x).trans (U.bounded_ok_iff m x).symm
  exact ⟨fun _ => rfl, fun _ h => (e _).mpr (s.incl _ h), fun _ h => s.enough _ ((e _).mp h)⟩

instance rankedAll_finiteMass : (U.rankedAll C).FiniteMass :=
  inferInstanceAs (U.boundedAll _).FiniteMass

variable [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]

instance rankedAll_mulClosed : (U.rankedAll C).full.MulClosed where
  mul := by
    rintro X Y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a*b, ENNReal.mul_ne_top ha hb, fun i => ?_⟩
    change ENNReal.ofReal (len (C i) (X i ⊗ₒ Y i)) ≤ _
    rw [len_tObj, ENNReal.ofReal_mul ((len _).nonneg _)]
    exact mul_le_mul' (hx i) (hy i)

instance rankedAll_unitClosed : (U.rankedAll C).full.UnitClosed where
  unit := by
    refine ⟨1, by simp, fun i => ?_⟩
    change ENNReal.ofReal (len (C i) (tUnit (C i))) ≤ 1
    simp [len_tUnit]

instance rankedAll_monoidal [Serre.Available.{max u v}] : (U.rankedAll C).Monoidal :=
  (U.rankedAll_subsystem C).monoidal

end OAI.NumberTheory.Langlands.UFrame
