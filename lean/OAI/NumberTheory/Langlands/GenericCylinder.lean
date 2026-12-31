module

public import OAI.NumberTheory.Langlands.GenericTensor
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.RankLip
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Tensor cylinders on generic fibers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac NNReal
open MeasureTheory

theorem AF.Exact.rankBound_sub {C D : Ac} [Abel C] [Abel D] [Measured C] [Measured D]
    {F : AF C D} (h : F.Exact) {K : ℝ} (hb : ∀ Y, len D (F Y) ≤ K * len C Y)
    (X : C) : RankBound (F.sub (X := X)) K := by
  intro S T hst
  have h' : gap (F.sub T) (F.sub S) ≤ K * gap T S := by
    rw [Sb.gap_eq_rk, Sb.gap_eq_rk, ← (len D).precomp_rk_incl_proj h]
    exact hb _
  simpa only [gap, inf_eq_right.mpr (F.sub_mono hst), inf_eq_right.mpr hst] using h'

universe u
variable [GenericKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C}
variable [LocalCore C] [SemTensor C] [TailTensor C]

omit [SemTensor C] [TailTensor C] in
theorem integrable_genLen (P : FG C) : Integrable (fun e ↦ genLen e P) (evalLaw C) :=
  (continuous_genLen P).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [SemTensor C] [TailTensor C] in
theorem bounded_genLen (P : FG C) : ∃ K : ℝ≥0, ∀ e, genLen e P ≤ K :=
  let ⟨a,h⟩ := (isCompact_range (continuous_genLen P)).bddAbove
  ⟨_, fun e ↦ (h (Set.mem_range_self e)).trans (Real.le_coe_toNNReal a)⟩

namespace FG

theorem len_tensor_bound {K : ℝ} (h : ∀ e, genLen e P ≤ K) (Q : FG C) :
    len (FG C) (P ⊗ₒ Q) ≤ K * len (FG C) Q := by
  rw [← integral_genLen, ← integral_genLen, ← integral_const_mul]
  apply integral_mono (integrable_genLen _) ((integrable_genLen _).const_mul _)
  intro e
  simp only [genLen_tensor]
  exact mul_le_mul_of_nonneg_right (h e) ((genLen e).nonneg _)

theorem len_tensor_eq {k : ℝ} (h : ∀ e, genLen e P = k) (Q : FG C) :
    len (FG C) (P ⊗ₒ Q) = k * len (FG C) Q := by
  rw [← integral_genLen, ← integral_genLen, ← integral_const_mul]
  simp [genLen_tensor,h]

theorem len_unit : len (FG C) (tUnit (FG C)) = 1 := by
  rw [← integral_genLen]
  simp [genLen_unit]

theorem rankBound_left {K : ℝ} (h : ∀ e, genLen e P ≤ K) (Q : FG C) :
    RankBound ((tLeft P).sub (X := Q)) K :=
  (tLeft_exact P).rankBound_sub (len_tensor_bound h) Q

theorem rankBound_right {K : ℝ} (h : ∀ e, genLen e Q ≤ K) (P : FG C) :
    RankBound ((tRight Q).sub (X := P)) K :=
  (tRight_exact Q).rankBound_sub
    (fun _ ↦ ((len _).iso (tBraid ..)).le.trans (len_tensor_bound h _)) P

def leftSlice (P Q : FG C) : RankLip (Sb Q) (Sb (P ⊗ₒ Q)) where
  toFun := (tLeft P).sub
  monotone := (tLeft P).sub_mono
  map_bot := AF.sub_bot _
  map_top := AF.sub_top _
  bound := let ⟨k,h⟩ := bounded_genLen P; ⟨k,k.2,rankBound_left h Q⟩

def rightSlice (P Q : FG C) : RankLip (Sb P) (Sb (P ⊗ₒ Q)) where
  toFun := (tRight Q).sub
  monotone := (tRight Q).sub_mono
  map_bot := AF.sub_bot _
  map_top := AF.sub_top _
  bound := let ⟨k,h⟩ := bounded_genLen Q; ⟨k,k.2,rankBound_right h P⟩

end FG

section Scalar
variable [Subsingleton (Eval C)]

omit [SemTensor C] [TailTensor C] [LengthComplete C] [GenericKit] in
theorem evlen_scalar (e : Eval C) (X : C) : evlen e X = len C X := by
  rw [← integral_evlen]
  have h : (fun z ↦ evlen z X) = fun _ ↦ evlen e X :=
    funext fun _ ↦ congrArg (fun z ↦ evlen z X) (Subsingleton.elim _ _)
  rw [h]
  simp

omit [SemTensor C] [TailTensor C] in
theorem genLen_scalar (e : Eval C) (P : FG C) : genLen e P = len (FG C) P := by
  change genLen e (gen C (FG.rep P)) = len (FG C) (gen C (FG.rep P))
  rw [len_gen, genLen_gen, evlen_scalar]

instance : TensorMeasured (FG C) where
  len_tObj P := FG.len_tensor_eq (fun e ↦ genLen_scalar e P)
  len_tUnit' := FG.len_unit

end Scalar
end OAI.NumberTheory.Langlands
