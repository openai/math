module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsColumns
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsStandard
public import OAI.NumberTheory.Langlands.WittVector.LocalRing

import OAI.NumberTheory.Langlands.BallField

/-!
# Tag regularity and lattice interpretation

A tag is regular, even modulo any depth. In field settings,
steps on cosets are genuine modifications.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]

local notation "A(" K ")" => WittVector p (unitBall K)
local notation "R(" K ")" => Witt.Frame p K

section

variable {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

lemma Tag.regular (t : Tag p K) : IsRegular t.α := by
  have h (a b) (e : t.α * a = t.α * b) : a = b := by
    apply Witt.Frame.algebraMap_injective
    exact t.unit.mul_right_inj.mp (by rw [← map_mul,← map_mul,e])
  exact ⟨fun _ _ => h _ _, fun a b e => h a b (by rw [mul_comm _ a,mul_comm _ b]; exact e)⟩

lemma Tag.mul_mem_depth (t : Tag p K) (s : ℝ) (a : A(K)) :
    t.α * a ∈ Tags.integralDepth p K s ↔ a ∈ Tags.integralDepth p K s := by
  rw [← Tags.comap_depth, Ideal.mem_comap, Ideal.mem_comap, map_mul]
  exact Ideal.unit_mul_mem_iff_mem _ t.unit
lemma Tag.leg (t : Tag p K) :
    Leg t.α (Ideal.Quotient.mk (Ideal.span {t.α})) :=
  Leg.quotient t.regular

end

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]

omit [PerfectRing K p] in
lemma Tags.localRing : IsLocalRing (A(K)) :=
  WittVector.isLocalRing ..

/-- This and `Coset.exists_sub`, `Coset.sub_injective` identify strings with chains
of free lattices. Applies e.g. with `t.leg`. -/
lemma Tag.modifies_iff (t : Tag p K) {B : Type} [CommRing B] {π : A(K) →+* B}
    (H : Leg t.α π) (s : Step n E) (L M : Coset n E (A(K)) (R(K))) :
    s.Modifies t.z L M ↔
      (if s.down then IsModification t.α π s.rank (L.sub s.factor) (M.sub s.factor)
       else IsModification t.α π s.rank (M.sub s.factor) (L.sub s.factor)) ∧
      ∀ e ≠ s.factor, L.sub e = M.sub e := by
  have : IsLocalRing (A(K)) := Tags.localRing
  exact Step.modifies_iff Witt.Frame.algebraMap_injective H rfl

end OAI.NumberTheory.Langlands.LatticeModifications
