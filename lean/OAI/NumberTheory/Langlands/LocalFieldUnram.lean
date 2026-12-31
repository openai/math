module

public import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective
public import OAI.NumberTheory.Langlands.LocalFieldFinite
public import OAI.NumberTheory.Langlands.RamificationIndices
public import OAI.NumberTheory.Langlands.ClosureHom.OfIntermediate
import OAI.NumberTheory.Langlands.DegreeMap
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Unramified extension of given degree

Here `unram K n` is the degree-n intermediate field fixed by
the kernel of the degree mod n. We compute the residue degree
by functoriality of the degree homomorphism.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Multiplicative IntermediateField

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

variable (n : ℕ) [NeZero n]

lemma fixingSubgroup_maxUnram : (maxUnram K).fixingSubgroup = AbsGal.inertia K :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_, AbsGal.inertia_isClosed K⟩

instance : IsGalois K (maxUnram K) := by
  rw [← InfiniteGalois.normal_iff_isGalois, fixingSubgroup_maxUnram]
  infer_instance

namespace AbsGal

/-- Degree reduced modulo n. -/
@[expose] def degreeMod : AbsGal K →ₜ* Multiplicative (ZMod n) where
  toFun σ := ofAdd (ZHat.toZMod n (degree K σ).toAdd)
  continuous_toFun := (ZHat.continuous_toZMod n).comp (degree K).continuous
  map_one' := by simp
  map_mul' := by simp

lemma toAdd_degreeMod (σ : AbsGal K) :
    (degreeMod K n σ).toAdd = ZHat.toZMod n (degree K σ).toAdd := rfl

lemma degreeMod_surjective : Function.Surjective (degreeMod K n) := by
  intro y
  obtain ⟨x, rfl⟩ := ofAdd.surjective y
  obtain ⟨z, rfl⟩ := ZHat.toZMod_surjective n x
  obtain ⟨σ, hσ⟩ := degree_surjective K (ofAdd z)
  exact ⟨σ, toAdd.injective (by rw [toAdd_degreeMod, hσ]; rfl)⟩

end AbsGal

/-- Unramified extension of degree n. -/
def unram : IntermediateField K (AlgClosure K) :=
  fixedField (AbsGal.degreeMod K n).ker

lemma fixingSubgroup_unram : (unram K n).fixingSubgroup = (AbsGal.degreeMod K n).ker := by
  have : T2Space (Multiplicative (ZMod n)) := inferInstanceAs (T2Space (ZMod n))
  exact InfiniteGalois.fixingSubgroup_fixedField
    ⟨_, isClosed_eq (AbsGal.degreeMod K n).continuous continuous_const⟩

instance : IsGalois K (unram K n) := by
  rw [← InfiniteGalois.normal_iff_isGalois, fixingSubgroup_unram]
  exact MonoidHom.normal_ker _

lemma finrank_unram : Module.finrank K (unram K n) = n := by
  let f := (AbsGal.degreeMod K n).toMonoidHom
  rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_unram]
  change f.ker.index = _
  rw [Subgroup.index_ker, f.range_eq_top.mpr (AbsGal.degreeMod_surjective K n),
    Subgroup.card_top, Nat.card_congr toAdd, Nat.card_eq_fintype_card, ZMod.card]

instance : FiniteDimensional K (unram K n) :=
  Module.finite_of_finrank_pos (by rw [finrank_unram]; exact NeZero.pos n)

lemma unram_le_maxUnram : unram K n ≤ maxUnram K := by
  rw [maxUnram, IntermediateField.le_iff_le, fixingSubgroup_unram]
  intro σ h
  change AbsGal.degreeMod K n σ = 1
  apply toAdd.injective
  simp only [AbsGal.toAdd_degreeMod, (AbsGal.mem_inertia _ _).mp h, toAdd_one, map_zero]

lemma ClosureHom.range_le_ker_degreeMod
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (f : ClosureHom K L) (hf : Continuous f.base) :
    f.range ≤ (AbsGal.degreeMod K n).ker ↔ n ∣ resDegree K L := by
  rw [← ZMod.natCast_eq_zero_iff]
  have H (σ : AbsGal L) :
      (AbsGal.degreeMod K n (f.galMap σ)).toAdd =
        (resDegree K L : ZMod n) * (AbsGal.degreeMod L n σ).toAdd := by
    rw [AbsGal.toAdd_degreeMod, AbsGal.toAdd_degreeMod, AbsGal.degree_galMap f hf,
      toAdd_pow, map_nsmul, nsmul_eq_mul]
  constructor
  · intro h
    obtain ⟨σ, e⟩ := AbsGal.degreeMod_surjective L n (ofAdd 1)
    have : AbsGal.degreeMod K n (f.galMap σ) = 1 := h ⟨σ, rfl⟩
    simpa only [H, e, toAdd_ofAdd, mul_one, toAdd_one] using congrArg toAdd this
  · rintro h _ ⟨σ, rfl⟩
    change AbsGal.degreeMod K n (f.galMap σ) = 1
    exact toAdd.injective (by rw [H, h, zero_mul, toAdd_one])

variable {K}

lemma unram_le_iff (E : IntermediateField K (AlgClosure K)) [FiniteDimensional K E] :
    unram K n ≤ E ↔ n ∣ resDegree K E := by
  have hiff : unram K n ≤ E ↔ E.fixingSubgroup ≤ (unram K n).fixingSubgroup := by
    rw [← IntermediateField.le_iff_le, InfiniteGalois.fixedField_fixingSubgroup]
  rw [hiff, fixingSubgroup_unram, ← ClosureHom.ofIntermediate_range,
    ClosureHom.range_le_ker_degreeMod]
  exact (isometry_algebraMap K E).continuous

variable (K)

lemma resDegree_unram : resDegree K (unram K n) = n := by
  refine Nat.dvd_antisymm ?_ ((unram_le_iff _ _).mp le_rfl)
  exact (dvd_mul_left _ (ramIndex K (unram K n))).trans
    (dvd_of_eq ((ramIndex_mul_resDegree _ _).trans (finrank_unram _ _)))

lemma ramIndex_unram : ramIndex K (unram K n) = 1 := by
  apply Nat.eq_of_mul_eq_mul_right (resDegree_pos K (unram K n))
  rw [one_mul, ramIndex_mul_resDegree, finrank_unram, resDegree_unram]

lemma unram_le_unram_iff (m : ℕ) [NeZero m] :
    unram K m ≤ unram K n ↔ m ∣ n := by
  rw [unram_le_iff, resDegree_unram]

end OAI.NumberTheory.Langlands
