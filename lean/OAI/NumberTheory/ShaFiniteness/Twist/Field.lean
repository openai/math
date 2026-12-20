module

public import OAI.NumberTheory.ShaFiniteness.Twist.Basic
public import OAI.NumberTheory.ShaFiniteness.Twist.Fixer

/-!
# Fields of definition for the twisted action
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Twist
open OAI.NumberTheory.RankCircuits.EC Module

variable {E : Geo} (T : Twist E) {K L : Amb} {P : Pt} {g h : AutC}

/-- Stabilizer under the twisted action. -/
def stabilizer (P : Pt) : Subgroup AutC where
  carrier := {g | T.twist g P = P}
  one_mem' := twist_one ..
  mul_mem' {g h} hg hh := by
    change T.twist _ _ = _
    rw [twist_mul, show T.twist h P = P from hh]
    exact hg
  inv_mem' {g} hg := by
    apply T.twist_injective g
    exact (twist_twist_inv ..).trans (Eq.symm hg)

lemma mem_stabilizer : g ∈ T.stabilizer P ↔ T.twist g P = P := Iff.rfl

lemma inv_mul_mem_stabilizer :
    g⁻¹ * h ∈ T.stabilizer P ↔ T.twist g P = T.twist h P := by
  rw [mem_stabilizer, twist_mul, ← (T.twist_injective g).eq_iff, twist_twist_inv, eq_comm]

variable {T}

lemma defined_iff_le : T.Defined K P ↔ fixer K ≤ T.stabilizer P :=
  ⟨fun h g => h g, fun h _ hg => h hg⟩

lemma Defined.field_le (h : T.Defined L P) (hKL : K ≤ L) : T.field K P ≤ L :=
  iInf_le_of_le L (iInf_le_of_le hKL (iInf_le _ h))

variable (T)

lemma le_field (K : Amb) (P : Pt) : K ≤ T.field K P :=
  le_iInf fun _ => le_iInf fun h => le_iInf fun _ => h

lemma numberField_field (K : Amb) [NumberField K] (h : P ∈ Algebraic E) :
    NumberField (T.field K P) := by
  obtain ⟨L,_,hL⟩ := T.exists_defined h
  exact numberField_mono ((hL.mono (le_sup_right (a := K))).field_le le_sup_left)

lemma fixer_field (K : Amb) (h : P ∈ Algebraic E) :
    fixer (T.field K P) = fixer K ⊓ T.stabilizer P := by
  obtain ⟨L,_,hL⟩ := T.exists_defined h
  let F := invariants (T.stabilizer P)
  have hf : fixer F = T.stabilizer P :=
    fixer_invariants _ L (defined_iff_le.mp hL)
  have hF : T.Defined F P := defined_iff_le.mpr hf.le
  suffices T.field K P = K ⊔ F by rw [this, fixer_sup, hf]
  refine le_antisymm ((hF.mono le_sup_right).field_le le_sup_left) ?_
  exact le_iInf fun _ => le_iInf fun h1 => le_iInf fun h2 =>
    sup_le h1 (invariants_le (defined_iff_le.mp h2))

lemma fixes_field_iff (h : P ∈ Algebraic E) :
    Fixes g (T.field K P) ↔ Fixes g K ∧ T.twist g P = P := by
  rw [← mem_fixer, T.fixer_field _ h]
  rfl

lemma defined_field (K : Amb) (h : P ∈ Algebraic E) :
    T.Defined (T.field K P) P :=
  fun _ hg => ((T.fixes_field_iff h).mp hg).2

lemma field_le (h : P ∈ Algebraic E) :
    T.field K P ≤ L ↔ K ≤ L ∧ T.Defined L P :=
  ⟨fun hL => ⟨(T.le_field K P).trans hL, (T.defined_field K h).mono hL⟩, fun r => r.2.field_le r.1⟩

/-- Orbit over K. -/
def orbit (K : Amb) (P : Pt) : Set Pt :=
  Set.range (fun g : fixer K => T.twist g P)

lemma mem_orbit {Q : Pt} : Q ∈ T.orbit K P ↔ ∃ g, Fixes g K ∧ T.twist g P = Q :=
  ⟨fun ⟨⟨g,h⟩,e⟩ => ⟨g,h,e⟩, fun ⟨g,h,e⟩ => ⟨⟨g,h⟩,e⟩⟩

lemma self_mem_orbit (K : Amb) (P : Pt) : P ∈ T.orbit K P :=
  T.mem_orbit.mpr ⟨1,Fixes.one _,twist_one ..⟩

lemma ncard_orbit (K : Amb) (P : Pt) :
    (T.orbit K P).ncard = (T.stabilizer P).relIndex (fixer K) := by
  rw [← Nat.card_coe_set_eq]
  exact (index_range ((T.stabilizer P).subgroupOf (fixer K))
    (fun g => T.twist g P) (fun _ _ => T.inv_mul_mem_stabilizer.symm)).symm

lemma finiteIndex_stabilizer (h : P ∈ Algebraic E) : (T.stabilizer P).FiniteIndex := by
  obtain ⟨L,_,hL⟩ := T.exists_defined h
  exact Subgroup.finiteIndex_of_le (defined_iff_le.mp hL)

lemma finite_orbit (K : Amb) (h : P ∈ Algebraic E) : (T.orbit K P).Finite := by
  have := T.finiteIndex_stabilizer h
  by_contra hinf
  apply Subgroup.FiniteIndex.index_ne_zero (H := T.stabilizer P)
  apply Subgroup.index_eq_zero_of_relIndex_eq_zero (K := fixer K)
  exact (T.ncard_orbit _ _).symm.trans (Set.Infinite.ncard hinf)

lemma finrank_field (K : Amb) [NumberField K] (h : P ∈ Algebraic E) :
    finrank ℚ (T.field K P) = (T.orbit K P).ncard * finrank ℚ K := by
  have := T.numberField_field K h
  rw [ncard_orbit, ← index_fixer, ← index_fixer, T.fixer_field K h,
    ← Subgroup.relIndex_mul_index (H := fixer K ⊓ _) inf_le_left,
    Subgroup.inf_relIndex_left]

lemma finrank_field_le (K : Amb) [NumberField K] (S : Finset Pt)
    (h : ∀ g, Fixes g K → T.twist g P ∈ S) :
    finrank ℚ (T.field K P) ≤ S.card * finrank ℚ K := by
  have halg := T.algebraic_of_finite_orbit S.finite_toSet
    (fun g hg => h g (hg.mono (le_alg K)))
  rw [T.finrank_field _ halg, ← Set.ncard_coe_finset]
  refine Nat.mul_le_mul_right _ (Set.ncard_le_ncard ?_ S.finite_toSet)
  rintro _ ⟨⟨g,hg⟩,rfl⟩
  exact h g hg

end OAI.NumberTheory.ShaFiniteness.Twist
