module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Pull

/-! # Product systems of orders -/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands.FundamentalCurve.Sites
open scoped BigOperators

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Orders

variable {k : Type} [CommRing k] {D : Display k} {ι : Type}

section Aux

variable {U V : D.Patch}

lemma image_prod (h : V ≤ U) (L : ι → Frac U) (s : Finset ι) :
    (∏ i ∈ s, L i).image h = ∏ i ∈ s, (L i).image h :=
  map_prod (show Frac U →* Frac V from
    ⟨⟨fun I => I.image h, Frac.image_one h⟩, Frac.image_mul h⟩) _ _

lemma prod_mem {L : ι → Frac U} {X : D.Test} {x : ι → U.sections X} {s : Finset ι}
    (h : ∀ i ∈ s, x i ∈ (L i).on X) :
    ∏ i ∈ s, x i ∈ (∏ i ∈ s, L i).on X := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    simpa only [map_one] using (Frac.algebraMap_mem_one (U := U) (X := X) 1)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact Frac.mul_mem_mul (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Aux

lemma patch_on_inf (U : ι → D.Patch) (X : D.Test) (s : Finset ι) :
    (s.inf U).on X = s.inf (fun i => (U i).on X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp only [Finset.inf_insert, Display.Patch.inf_on, ih]

open PrimeSpectrum in
lemma basicOpen_prod {R : Type} [CommRing R] (x : ι → R) (s : Finset ι) :
    basicOpen (∏ i ∈ s, x i) = s.inf (fun i => basicOpen (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.prod_insert h, basicOpen_mul, ih, Finset.inf_insert]

variable {P : Type} {Q : ι → Type}
variable [AddCommGroup P] [Module ℝ P] [∀ i, AddCommGroup (Q i)] [∀ i, Module ℝ (Q i)]

/-- Data for taking products of orders, indexed by different profile spaces. -/
structure Parts (D : Display k) (P : Type) (Q : ι → Type)
    [AddCommGroup P] [Module ℝ P] [∀ i, AddCommGroup (Q i)] [∀ i, Module ℝ (Q i)] where
  orders (i : ι) : Orders D (Q i)
  proj (i : ι) : P →ₗ[ℝ] Q i

namespace Parts

variable [Fintype ι]
variable (A : Parts D P Q)

/-- Support lists. -/
abbrev S := (i : ι) → (A.orders i).S

def patch (s : A.S) : D.Patch := Finset.univ.inf fun i => (A.orders i).patch (s i)

lemma patch_le (s : A.S) (i : ι) : A.patch s ≤ (A.orders i).patch (s i) :=
  Finset.inf_le (Finset.mem_univ i)

/-- Product of orders on all factors. -/
abbrev product : Orders D P where
  S := A.S
  support p i := (A.orders i).support (A.proj i p)
  patch := A.patch
  ideal s p := ∏ i, ((A.orders i).ideal (s i) (A.proj i p)).image (A.patch_le s i)

lemma product_ideal (s : A.S) (p : P) :
    A.product.ideal s p =
      ∏ i, ((A.orders i).ideal (s i) (A.proj i p)).image (A.patch_le s i) := rfl

lemma product_M (s : A.S) :
    A.product.M s = ∏ i, ((A.orders i).M (s i)).image (A.patch_le s i) := by
  rw [M, product_ideal]
  simp only [map_zero]

lemma fits {s : A.S} {p : P} :
    A.product.Fits s p ↔ ∀ i, (A.orders i).Fits (s i) (A.proj i p) := Iff.rfl

variable [Lattice P] [∀ i, Lattice (Q i)] [∀ i, (A.orders i).Law]

omit [Lattice P] in
lemma patch_anti : Antitone A.patch :=
  fun _ _ h => Finset.inf_mono_fun fun i _ => Law.patch_anti (h i)

/-- The product inherits the laws for orders. -/
lemma law (hm : ∀ i, Monotone (A.proj i))
    (ha : ∀ i p, A.proj i |p| = |A.proj i p|) :
    A.product.Law where
  zero_fits s := A.fits.mpr fun i => by rw [map_zero]; exact .zero
  add_fits hp hq := A.fits.mpr fun i => by
    rw [map_add]
    exact (A.fits.mp hp i).add (hq i)
  smul_fits c hp := A.fits.mpr fun i => by
    rw [map_smul]
    exact (A.fits.mp hp i).smul c
  fits_abs_le hq h := A.fits.mpr fun i => (A.fits.mp hq i).of_abs_le (by
    rw [← ha, ← ha]
    exact hm i h)
  patch_bot := top_unique (Finset.le_inf fun _ _ => Law.patch_bot.ge)
  patch_anti := A.patch_anti
  ideal_add hp hq := by
    rw [product_ideal, product_ideal, product_ideal, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, Law.ideal_add (A.fits.mp hp i) (hq i), Frac.image_mul]
  ideal_anti hp hq h :=
    Finset.prod_le_prod fun i _ => Frac.image_mono _
      (Law.ideal_anti (A.fits.mp hp i) (hq i) (hm i h))
  enlarge {s t p} h hp := by
    rw [product_M, product_ideal, product_ideal, image_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Frac.image_image]
    conv =>
      rhs
      rw [← Law.enlarge (h i) (A.fits.mp hp i), Frac.image_mul, Frac.image_image]
  ordinary s := by
    rw [product_M]
    refine Finset.prod_le_one fun i _ => ?_
    exact (Frac.image_mono _ (Law.ordinary _)).trans (Frac.image_one _).le
  full {s p X} h hp := by
    rw [product_ideal, ← Finset.prod_const_one (s := Finset.univ (α := ι))]
    refine prod_mem fun i _ => ?_
    have he := top_unique (h.ge.trans (A.patch_le _ i _))
    simpa only [map_one] using Frac.res_mem_image (A.patch_le _ i) (Law.full he (A.fits.mp hp i))

open PrimeSpectrum

omit [Lattice P] [∀ i, Lattice (Q i)] [∀ i, (A.orders i).Law] in
lemma gate {s : A.S} {p : P} {X : D.Test} {g : ι → X.base.unop}
    (hg : ∀ i, (A.orders i).Gate (s i) (A.proj i p) X (g i)) :
    A.product.Gate s p X (∏ i, g i) where
  fit := A.fits.mpr fun i => (hg i).fit
  mem := by
    rw [map_prod, product_ideal]
    exact prod_mem fun i _ => by
      simpa only [AlgHom.commutes] using Frac.res_mem_image (A.patch_le _ i) (hg i).mem
  small := by
    change _ ≤ (A.patch s).on X
    rw [patch, patch_on_inf, basicOpen_prod]
    exact Finset.inf_mono_fun fun i _ => (hg i).small
  large := by
    choose t ht using fun i => (hg i).large
    refine ⟨t, ?_⟩
    rw [basicOpen_prod]
    exact Finset.le_inf fun i _ => (A.patch_le _ i _).trans (ht i)

omit [∀ i, (A.orders i).Law] in
lemma gates (hm : ∀ i, Monotone (A.proj i)) (hg : ∀ i, (A.orders i).Gates) :
    A.product.Gates := by
  intro X s p fit hp
  choose g hg using fun i => hg i X _ _ (A.fits.mp fit i) (by simpa only [map_zero] using hm i hp)
  exact ⟨_, A.gate hg⟩

variable {E : Display k} {R : Type} [AddCommGroup R] [Module ℝ R]
variable {L : Orders E R} {F : DisplayMap D E} {φ : R →ₗ[ℝ] P}

omit [Lattice P] in
lemma transports_to_factor {s : L.S} {t : A.S}
    (i : ι) {f : R →ₗ[ℝ] Q i}
    (h : L.Transports (A.orders i) F f s (t i))
    (hi : ∀ p, A.proj i (φ p) = f p)
    (hj : ∀ j ≠ i, ∀ p, A.proj j (φ p) = 0) :
    L.Transports A.product F φ s t where
  fit hp := A.fits.mpr fun j => by
    obtain rfl | ne := eq_or_ne j i
    · rw [hi]
      exact h.fit hp
    · rw [hj j ne]
      exact .zero
  patch := (A.patch_le t i).trans h.patch
  ideal {p} hp := by
    classical
    rw [product_M, product_ideal]
    conv => lhs; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    conv => rhs; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [hi, ← mul_assoc, ← h.ideal hp, Frac.image_mul, Frac.image_image]
    exact congrArg _ (Finset.prod_congr rfl fun j hj' => by
      rw [hj j (Finset.mem_erase.mp hj').1])

lemma comparable_to_factor [Lattice R]
    (i : ι) {f : R →ₗ[ℝ] Q i}
    (h : L.Comparable (A.orders i) F f)
    (hi : ∀ p, A.proj i (φ p) = f p)
    (hj : ∀ j ≠ i, ∀ p, A.proj j (φ p) = 0)
    (hm : Monotone φ) :
    L.Comparable A.product F φ where
  mono := hm
  transports s := by
    classical
    obtain ⟨t, ht⟩ := h.transports s
    use Function.update (⊥ : A.S) i t
    apply A.transports_to_factor i _ hi hj
    rwa [Function.update_self]

end Parts
end OAI.NumberTheory.Langlands.HeckeLFunctions.Orders
