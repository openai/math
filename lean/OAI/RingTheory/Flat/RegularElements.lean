module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Regular elements under flat extensions

If multiplication by an element is injective, then so is multiplication by its
image in a flat algebra. If the algebra map is injective, regularity is also reflected.
Divisibility descends when the algebra map is faithfully flat.
-/

public section

namespace OAI.RingTheory.Flat

variable {R S : Type*}

/-- Scalar extension along a flat algebra preserves regularity. -/
lemma isRegular_algebraMap [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Module.Flat R S] (a : R) (ha : IsRegular a) : IsRegular (algebraMap R S a) := by
  apply isLeftRegular_iff_isRegular.mp
  change Function.Injective (fun x : S => algebraMap R S a * x)
  simpa only [IsSMulRegular, Algebra.smul_def] using
    Module.Flat.isSMulRegular_of_isRegular (M := S) ha

/-- The ring homomorphism form of preservation of regularity. -/
lemma isRegular_map [CommRing R] [CommRing S] (f : R →+* S) (hf : f.Flat)
    {a : R} (ha : IsRegular a) : IsRegular (f a) := by
  let := f.toAlgebra
  have : Module.Flat R S := hf
  exact isRegular_algebraMap (S := S) a ha

/-- A flat ring homomorphism maps the submonoid of non-zero-divisors into
the submonoid of non-zero-divisors of its codomain. -/
lemma map_mem_nonZeroDivisors [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.Flat) {x : R} (hx : x ∈ nonZeroDivisors R) :
    f x ∈ nonZeroDivisors S :=
  (isRegular_map f hf (isRegular_iff_mem_nonZeroDivisors.mpr hx)).mem_nonZeroDivisors

/-- Reflection requires only an injective multiplicative map. -/
theorem isRegular_of_map_of_injective [Mul R] [Mul S] {F : Type*}
    [FunLike F R S] [MulHomClass F R S] {f : F} (hf : Function.Injective f)
    {a : R} (h : IsRegular (f a)) : IsRegular a :=
  ⟨fun _ _ e => hf (h.left (by simpa only [map_mul] using congrArg f e)),
   fun _ _ e => hf (h.right (by simpa only [map_mul] using congrArg f e))⟩

/-- A flat, injective algebra map preserves and reflects regularity. -/
theorem isRegular_algebraMap_iff [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Module.Flat R S] [FaithfulSMul R S] {a : R} :
    IsRegular (algebraMap R S a) ↔ IsRegular a :=
  ⟨isRegular_of_map_of_injective (FaithfulSMul.algebraMap_injective R S), isRegular_algebraMap a⟩

/-- A faithfully flat algebra map preserves and reflects divisibility. -/
theorem algebraMap_dvd_iff [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] {a b : R} :
    algebraMap R S a ∣ algebraMap R S b ↔ a ∣ b := by
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    ← Set.image_singleton, ← Ideal.map_span, ← Ideal.mem_comap,
    Ideal.comap_map_eq_self_of_faithfullyFlat]

end OAI.RingTheory.Flat
