module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Witt

import OAI.NumberTheory.Langlands.Witt.Frame.FrameUnit

/-!
# Tags

A generalized tag is any element agreeing with `p` through some positive
depth. Includes the standard manuscript tags `p-[q]` for small `q`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K

variable (p K) in
@[ext] structure Tag where
  α : A
  deep : ∃ s, 0 < s ∧ α - p ∈ Tags.integralDepth p K s

namespace Tag

lemma unit (t : Tag p K) : IsUnit (algebraMap A R t.α) := by
  obtain ⟨s, hs, e⟩ := t.deep
  have hp : 0 < Real.log p :=
    Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out))
  rw [← Tags.comap_depth, Ideal.mem_comap, map_sub, map_natCast] at e
  exact Witt.Frame.isUnit_of_sub_mem (div_pos hs hp) e Witt.Frame.p_isUnit

def z (t : Tag p K) : Rˣ := t.unit.unit

@[simp] lemma z_val (t : Tag p K) :
    t.z.val = algebraMap A R t.α := rfl

variable (p K) in
/-- Residual tag. -/
def residual : Tag p K :=
  ⟨p, 1, zero_lt_one, by rw [sub_self]; exact zero_mem _⟩

@[simp] lemma residual_α : (residual p K).α = p := rfl

variable (p) in
/-- Standard tag. -/
def standard (q : unitBall K) (hq : ‖q‖ < 1) : Tag p K where
  α := p - WittVector.teichmuller p q
  deep := by
    obtain ⟨s, hs, h⟩ := Witt.Frame.teichmuller_small (p := p) hq
    have hp : 0 < Real.log p :=
      Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out))
    refine ⟨s * Real.log p, mul_pos hs hp, ?_⟩
    rw [Tags.integralDepth, mul_div_cancel_right₀ _ hp.ne', sub_right_comm, sub_self, zero_sub]
    exact neg_mem h

lemma standard_α (q : unitBall K) (hq : ‖q‖ < 1) :
    (standard p q hq).α = p - WittVector.teichmuller p q := rfl

end Tag

namespace Tags

variable (P) in
def ofTag (π : E ≃ E) (t : P.Panel → Tag p K) : Tags P A R :=
  witt P π (fun i => (t i).α) (fun i => (t i).unit)

lemma ofTag_tag (π : E ≃ E) (t : P.Panel → Tag p K) (i) :
    (ofTag P π t).tag i = (t i).α := rfl

lemma ofTag_z (π : E ≃ E) (t : P.Panel → Tag p K) (i) :
    (ofTag P π t).z i = (t i).z := rfl

variable (p P) in
abbrev standard (π : E ≃ E) (q : P.Panel → unitBall K) (hq : ∀ i, ‖q i‖ < 1) :
    Tags P A R :=
  ofTag P π (fun i => Tag.standard p (q i) (hq i))

end Tags
end OAI.NumberTheory.Langlands.LatticeModifications
