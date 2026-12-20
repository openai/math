module

public import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Partial regular parameters

A family in the maximal ideal `m` satisfies `PartialParameters` when its
images in `m/m²` are linearly independent over the residue field. In a
regular local ring such a family extends to a regular system of parameters.

The coefficient criterion `PartialParameters.of_coeff_mem` detects independence
by testing finite relations modulo `m²`. It also shows that independence descends
along local homomorphisms and is preserved by replacing elements by associates.
-/

@[expose] public section

open IsLocalRing

namespace OAI.RingTheory.LocalAlgebra

variable {ι κ R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

/-- The family consists of maximal ideal members independent modulo the square. -/
def PartialParameters (x : ι → R) : Prop :=
  ∃ h : ∀ i, x i ∈ maximalIdeal R, LinearIndependent (ResidueField R)
    (fun i => (maximalIdeal R).toCotangent ⟨x i, h i⟩)

namespace PartialParameters

variable {x : ι → R}

lemma mem (hx : PartialParameters x) : ∀ i, x i ∈ maximalIdeal R := hx.choose

lemma linearIndependent (hx : PartialParameters x) : LinearIndependent (ResidueField R)
    (fun i => (maximalIdeal R).toCotangent ⟨x i, hx.mem i⟩) :=
  hx.choose_spec

lemma comp (hx : PartialParameters x) (f : κ → ι) (hf : Function.Injective f) :
    PartialParameters (fun i => x (f i)) :=
  ⟨fun _ => hx.mem _, hx.linearIndependent.comp f hf⟩

lemma notMem_sq (hx : PartialParameters x) (i : ι) : x i ∉ maximalIdeal R ^ 2 :=
  fun h => hx.linearIndependent.ne_zero i (((maximalIdeal R).toCotangent_eq_zero _).mpr h)

lemma ne_zero (hx : PartialParameters x) (i : ι) : x i ≠ 0 := by
  intro h
  apply hx.notMem_sq i
  rw [h]
  exact zero_mem _

lemma finite [IsNoetherianRing R] (hx : PartialParameters x) : Finite ι :=
  hx.linearIndependent.finite

lemma empty [IsEmpty ι] (x : ι → R) : PartialParameters x :=
  ⟨isEmptyElim, linearIndependent_empty_type⟩

lemma singleton [Unique ι] {a : R} (ha : a ∈ maximalIdeal R) (ha' : a ∉ maximalIdeal R ^ 2) :
    PartialParameters (fun _ : ι => a) :=
  ⟨fun _ => ha, linearIndependent_unique_iff.mpr fun h =>
    ha' (((maximalIdeal R).toCotangent_eq_zero _).mp h)⟩

lemma span_le (hx : PartialParameters x) : Ideal.span (Set.range x) ≤ maximalIdeal R :=
  Ideal.span_le.mpr <| Set.range_subset_iff.mpr hx.mem

lemma span_ne_top (hx : PartialParameters x) : Ideal.span (Set.range x) ≠ ⊤ :=
  ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hx.span_le

private lemma sum_criterion (hx : ∀ i, x i ∈ maximalIdeal R) (s : Finset ι) (g : ι → R) :
    (∑ i ∈ s, residue R (g i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩) = 0 ↔
      (∑ i ∈ s, g i * x i) ∈ maximalIdeal R ^ 2 := by
  have hr (a : R) (v : CotangentSpace R) : residue R a • v = a • v :=
    IsScalarTower.algebraMap_smul (ResidueField R) _ _
  simp_rw [hr, ← map_smul, ← map_sum, Ideal.toCotangent_eq_zero, Submodule.coe_sum]
  rfl

/-- Coordinate criterion: in a relation mod the square, all coefficients are nonunits. -/
lemma coeff_mem (hx : PartialParameters x) (s : Finset ι) (g : ι → R)
    (h : (∑ i ∈ s, g i * x i) ∈ maximalIdeal R ^ 2) : ∀ i ∈ s, g i ∈ maximalIdeal R :=
  fun i hi => (residue_eq_zero_iff _).mp ((linearIndependent_iff'.mp hx.linearIndependent)
    s (fun i => residue R (g i)) ((sum_criterion hx.mem s g).mpr h) i hi)

/-- Converse coordinate criterion. -/
lemma of_coeff_mem (hx : ∀ i, x i ∈ maximalIdeal R)
    (h : ∀ (s : Finset ι) (g : ι → R),
      (∑ i ∈ s, g i * x i) ∈ maximalIdeal R ^ 2 → ∀ i ∈ s, g i ∈ maximalIdeal R) :
    PartialParameters x := by
  refine ⟨hx, linearIndependent_iff'.mpr ?_⟩
  intro s g
  choose g' eqn using fun i => residue_surjective (g i)
  simp_rw [← eqn, sum_criterion, residue_eq_zero_iff]
  exact h s g'

lemma coeff_mem_univ [Fintype ι] (hx : PartialParameters x) (g : ι → R)
    (h : (∑ i, g i * x i) ∈ maximalIdeal R ^ 2) : ∀ i, g i ∈ maximalIdeal R :=
  fun i => hx.coeff_mem _ g h i (Finset.mem_univ _)

lemma of_coeff_mem_univ [Fintype ι] (hx : ∀ i, x i ∈ maximalIdeal R)
    (h : ∀ g : ι → R, (∑ i, g i * x i) ∈ maximalIdeal R ^ 2 → ∀ i, g i ∈ maximalIdeal R) :
    PartialParameters x := by
  refine ⟨hx, Fintype.linearIndependent_iff.mpr ?_⟩
  intro g
  choose g' eqn using fun i => residue_surjective (g i)
  simp_rw [← eqn, sum_criterion, residue_eq_zero_iff]
  exact h g'

lemma of_map (f : R →+* S) [IsLocalHom f] (hx : PartialParameters (fun i => f (x i))) :
    PartialParameters x := by
  refine of_coeff_mem (fun i => ?_) ?_
  · rw [← maximalIdeal_comap f]
    exact hx.mem i
  intro s g h i hi
  have m := Ideal.mem_map_of_mem f h
  rw [Ideal.map_pow, map_sum] at m
  simp_rw [map_mul] at m
  rw [← maximalIdeal_comap f]
  exact hx.coeff_mem s (fun i => f (g i)) (Ideal.pow_right_mono (map_maximalIdeal_le f) 2 m) i hi

lemma map_equiv (hx : PartialParameters x) (e : R ≃+* S) : PartialParameters (fun i => e (x i)) := by
  apply of_map (e.symm : S →+* R)
  simpa using hx

lemma of_associated (hx : PartialParameters x) {y : ι → R} (h : ∀ i, Associated (x i) (y i)) :
    PartialParameters y := by
  refine of_coeff_mem (fun i => Ideal.mem_of_dvd _ (h i).dvd (hx.mem i)) ?_
  choose u hu using h
  intro s g h' i hi
  have hsum : ∀ j, g j * (u j : R) * x j = g j * y j := fun j => by
    rw [mul_assoc, mul_comm (u j : R), hu]
  have := hx.coeff_mem s (fun j => g j * (u j : R)) (by simpa only [hsum] using h') i hi
  simpa using (maximalIdeal R).mul_mem_right (↑(u i)⁻¹) this

lemma not_dvd (hx : PartialParameters x) {i j : ι} (hne : i ≠ j) : ¬ (x i ∣ x j) := by
  classical
  rintro ⟨a, ha⟩
  have := hx.coeff_mem {i, j} (fun k => if k = i then -a else 1)
    (by simp [hne, Ne.symm hne, ha, mul_comm (x i) a]) j (by simp)
  simp [Ne.symm hne] at this

lemma not_associated (hx : PartialParameters x) {i j : ι} (hne : i ≠ j) :
    ¬ Associated (x i) (x j) :=
  fun h => hx.not_dvd hne h.dvd

lemma injective (hx : PartialParameters x) : Function.Injective x :=
  fun _ _ h => by_contra fun h' => hx.not_dvd h' (dvd_of_eq h)

lemma of_sub_mem_sq (hx : PartialParameters x) {y : ι → R}
    (h : ∀ i, y i - x i ∈ maximalIdeal R ^ 2) : PartialParameters y := by
  have hy (i) : y i ∈ maximalIdeal R :=
    sub_add_cancel (y i) (x i) ▸ add_mem (Ideal.pow_le_self two_ne_zero (h i)) (hx.mem i)
  refine ⟨hy, ?_⟩
  have e : ∀ i, (maximalIdeal R).toCotangent ⟨y i, hy i⟩ =
      (maximalIdeal R).toCotangent ⟨x i, hx.mem i⟩ :=
    fun i => (maximalIdeal R).toCotangent_eq.mpr (h i)
  rw [funext e]
  exact hx.linearIndependent

end PartialParameters
end OAI.RingTheory.LocalAlgebra
