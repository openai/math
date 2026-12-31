module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Space

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


section affD
open PrimeSpectrum TopologicalSpace
variable {R : Type*} [CommRing R]

/-- Open of an ideal. -/
def affD (I : Ideal R) : Opens (PrimeSpectrum R) :=
  ⟨_, (isClosed_zeroLocus I).isOpen_compl⟩

theorem coe_affD (I : Ideal R) :
    (↑(affD I) : Set (PrimeSpectrum R)) = (zeroLocus I)ᶜ := rfl

theorem mem_affD (I : Ideal R) (p : PrimeSpectrum R) :
    p ∈ affD I ↔ ¬ I ≤ p.asIdeal := Iff.rfl

theorem affD_le_iff (I J : Ideal R) : affD I ≤ affD J ↔ I ≤ J.radical := by
  change (zeroLocus (I : Set R))ᶜ ≤ (zeroLocus (J : Set R))ᶜ ↔ _
  rw [compl_le_compl_iff_le]
  exact zeroLocus_subset_zeroLocus_iff _ _

theorem affD_mono : Monotone (affD (R := R)) :=
  fun _ _ h => (affD_le_iff _ _).2 (h.trans Ideal.le_radical)

@[simp] theorem affD_eq_top_iff (I : Ideal R) : affD I = ⊤ ↔ I = ⊤ := by
  rw [← Opens.coe_inj, Opens.coe_top, coe_affD, Set.compl_univ_iff, zeroLocus_empty_iff_eq_top]

@[simp] theorem affD_top : affD (⊤ : Ideal R) = ⊤ := (affD_eq_top_iff _).2 rfl

@[simp] theorem affD_bot : affD (⊥ : Ideal R) = ⊥ := by
  ext
  simp [mem_affD]

theorem affD_sup (I J : Ideal R) : affD (I ⊔ J) = affD I ⊔ affD J := by
  simp [← Opens.coe_inj, coe_affD, zeroLocus_sup, Set.compl_inter]

theorem affD_mul (I J : Ideal R) : affD (I * J) = affD I ⊓ affD J := by
  simp [← Opens.coe_inj, coe_affD, zeroLocus_mul]

theorem affD_span_singleton (x : R) : affD (Ideal.span {x}) = basicOpen x := by
  simp [← Opens.coe_inj, coe_affD]

theorem basicOpen_le_affD_iff (x : R) (I : Ideal R) :
    basicOpen x ≤ affD I ↔ x ∈ I.radical := by
  rw [← affD_span_singleton, affD_le_iff, Ideal.span_singleton_le_iff_mem]

theorem basicOpen_le_affD {x : R} {I : Ideal R} (h : x ∈ I) : basicOpen x ≤ affD I :=
  (basicOpen_le_affD_iff _ _).2 (Ideal.le_radical h)

end affD

variable {k : Type} [CommRing k]
variable {R S T : Aff k}

theorem preimage_affD (f : S ⟶ T) (I : Ideal T.unop) :
    preimage f (affD I) = affD (I.map (coeff f)) := by
  ext p
  change p ∈ preimage f (affD I) ↔ p ∈ affD _
  rw [mem_preimage, mem_affD, mem_affD, Ideal.map_le_iff_le_comap]
  rfl

theorem preimage_basicOpen (f : S ⟶ T) (a : T.unop) :
    preimage f (PrimeSpectrum.basicOpen a) = PrimeSpectrum.basicOpen (coeff f a) :=
  PrimeSpectrum.comap_basicOpen _ _

@[simp] theorem map_coeff_id (I : Ideal S.unop) :
    I.map (coeff (𝟙 S)) = I := Ideal.map_id I

theorem map_coeff_comp (f : R ⟶ S) (g : S ⟶ T) (I : Ideal T.unop) :
    I.map (coeff (f ≫ g)) = (I.map (coeff g)).map (coeff f) :=
  (Ideal.map_map _ _).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
