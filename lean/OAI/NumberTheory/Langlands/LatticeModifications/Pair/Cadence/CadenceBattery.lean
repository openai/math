module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
public import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Annual batteries

In MS-style programs on a step, the battery can have length exactly
one in almost every component of the step. (Discard the negligible
set or supply arbitrary replacements there.)
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence

open scoped Ac
open Filter Topology

variable {I : Type} (F : UFrame I) (A : I → Ac.{0})
  [∀ i, Abel (A i)] [∀ i, Measured (A i)] [∀ i, Tensor (A i)]
  [∀ i, TensorMeasured (A i)] [Serre.Available.{0}]

@[expose] public def annual : Batteries (F.ranked A).cat where
  ok B := ∀ᶠ i in F.f, len (A i) (B.rep i) = 1
  one {B} hb := tendsto_nhds_unique (F.ranked_transfers A B)
    (tendsto_const_nhds.congr' (hb.mono fun _ => Eq.symm))


public theorem annual_enough [∀ i, AllLengths (A i)] : (annual F A).Enough := by
  intro B b
  let r := fun i => len (A i) (B.rep i)
  have t : Tendsto r F.f (𝓝 1) := b ▸ F.ranked_transfers A B
  choose c hc using fun i => AllLengths.exists_len (C := A i) (r i)⁻¹
    (inv_nonneg_of_nonneg ((len (A i)).nonneg _))
  have h : Tendsto (fun i => len (A i) (c i)) F.f (𝓝 1) := by
    simp_rw [hc]
    simpa using t.inv₀ one_ne_zero
  let C := (F.ranked A).obj c ⟨_,h.eventually (ge_mem_nhds (lt_add_one _))⟩
  refine ⟨C, tendsto_nhds_unique (F.ranked_transfers A C) h,
    (t.eventually (lt_mem_nhds zero_lt_one)).mono fun i hi => ?_⟩
  change len (A i) (c i ⊗ₒ B.rep i) = 1
  rw [len_tObj,hc]
  exact inv_mul_cancel₀ (ne_of_gt hi)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence
