module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.StepGrading
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.NormalPairs
public import OAI.NumberTheory.Transcendence.Schanuel.Signs.Basic

/-!
# Restriction to high bits

Split the width into a low and a high part. If the low part vanishes, restriction
preserves the directed distance and reflects normality on the initial interval.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace BackwardExtension

open Register Growth.LimitState

variable {ι α : Type}

structure BitSplit (M : DigitScale ι) where
  L : ι → ℕ
  le_N : L ≤ M.N
  short : M.eval (fun i => (L i : ℝ)) ≤ 3

namespace BitSplit

variable {M : DigitScale ι} (C : BitSplit M)

def high := C.L + M.N

def low := M.N - C.L

lemma width_eq : M.width = C.low + C.high := by
  rw [low,high,← add_assoc]
  ext i; simp only [Pi.sub_apply,Pi.add_apply,DigitScale.width,Nat.sub_add_cancel (C.le_N i)]

lemma high_le : C.high ≤ M.width := by rw [C.width_eq]; exact le_add_self

lemma N_le : M.N ≤ C.high := le_add_self

lemma L_le : C.L ≤ C.high := le_self_add

lemma low_le : C.low ≤ M.width := by rw [C.width_eq]; exact le_self_add

lemma finite (α : Type) [Finite α] :
    ∃ c : ℝ, M.mass (fun i => ComplexDigits (C.L i) α) ≤ algebraMap ℝ _ c := by
  rw [bus_mass]
  refine ⟨Nat.card α * (2 * Real.log 2) * 3,?_⟩
  rw [map_mul _ _ 3,map_ofNat _ 3]
  apply mul_le_mul_of_nonneg_left C.short
  simpa only [map_zero] using (algebraMap_strictMono (RealGerm M.U)).monotone
    (show 0 ≤ Nat.card α * (2 * Real.log 2) by positivity)

variable [StateSpace.Facts] [Finite α]

/-- Interval above marker whose low grade is still cold. -/
structure Cold (j : FullRegister M α) : Prop where
  band : j.Band 0 1
  marker_le : FullRegister.marker M α ≤ j
  lowBits_eq : lowBits C.low j = anchor _ _ 0

lemma Cold.gain {j : FullRegister M α} (h : C.Cold j) :
    (highBits C.high j).length - (highBits C.high (anchor _ _ 0 : FullRegister M α)).length =
      j.length - (anchor _ _ 0 : FullRegister M α).length := by
  rw [length_sub_highBits_iff C.width_eq h.band.lower,h.lowBits_eq,lowBits_anchor C.low_le]

variable [DigitScale.Facts]

lemma marker_high :
    highBits C.high (FullRegister.marker M α) = step _ _ _ C.L := by
  rw [FullRegister.marker, highBits_step C.high_le]
  congr 1
  ext i; simp only [high, Pi.sub_apply, Pi.add_apply,DigitScale.width]
  have : C.L i ≤ M.N i := C.le_N i
  omega

lemma split_marker_high :
    relabel (bitsChart α (show C.high = C.L + M.N from rfl))
      (highBits C.high (FullRegister.marker M α)) =
      pack (anchor _ _ 0) (anchor _ _ 1) := by
  rw [marker_high]
  exact step_split ..

lemma high_marker_normal :
    Normal (anchor _ _ 1) (highBits C.high (FullRegister.marker M α)) := by
  rw [marker_high]
  have e : C.high = C.L + M.N := rfl
  obtain ⟨_,hc⟩ := C.finite α
  apply normal_reflect
    (normal_of_mass (lowBits C.L _) (lowBits C.L _) hc) _ _
    (fun _ _ => by rw [←lowBits_shift C.L_le]; exact D_lowBits C.L_le _ _)
    (fun _ _ => by rw [←lowBits_shift C.L_le]; exact D_lowBits C.L_le _ _)
  · apply Eq.ge
    rw [Signs.low_high_iff e (band_step ..).upper,
      highBits_above e (band_step ..) le_rfl, highBits_anchor C.N_le]
  · rw [LimitState.le_def.mp (band_step ..).upper]
    exact D_nonneg ..

lemma Cold.here {j : FullRegister M α} (h : C.Cold j) :
    Here (FullRegister.marker M α) j := by
  refine ⟨h.band, ?_⟩
  have m := (FullRegister.band_marker M α).lower
  exact normal_reflect
    ((C.high_marker_normal).symm.middle (highBits_mono C.high_le h.marker_le)
      (h.band.highBits C.high_le).upper)
    ((intervalContraction_highBits C.high_le).D_eq (h.gain C) ⟨m,h.marker_le⟩ ⟨h.band.lower,le_rfl⟩).ge
    ((intervalContraction_highBits C.high_le).D_eq (h.gain C) ⟨h.band.lower,le_rfl⟩ ⟨m,h.marker_le⟩).ge
    (fun _ _ => by rw [← highBits_shift C.high_le]; exact D_highBits C.high_le _ _)
    (fun _ _ => by rw [← highBits_shift C.high_le]; exact D_highBits C.high_le _ _)

end BitSplit

open Signs

lemma starts_resolved [StateSpace.Facts] [DigitScale.Facts] {M : DigitScale ι} [Finite α]
    {x : FullRegister M α} (hx : x.Band 0 1) (h : FullRegister.marker M α ≤ x) :
    Resolved (FullRegister.marker M α) x := by
  refine ⟨0, ?_⟩
  have e : M.width = M.N+M.N := rfl
  have w : M.width = cut M 0 + M.N := by
    ext; simp only [cut,DigitScale.width,Pi.add_apply,zero_mul,Nat.ceil_zero,add_zero,
      min_eq_right (Nat.le_add_right _ _)]
  exact (low_high_iff w h).mpr ((highBits_above e (FullRegister.band_marker ..) le_rfl).trans
    (highBits_above e hx h).symm)

end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel
