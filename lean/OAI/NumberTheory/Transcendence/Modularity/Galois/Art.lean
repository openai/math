module

public import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob
public import OAI.NumberTheory.Transcendence.Arith.Local.Degree
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Local abelian characters

`abCoord` takes (arithmetic degree, cyclotomic); thus on `art q x`, its
second coordinate is inverse unit part.

Many results use `LocalKW`, which says that these together capture
the topological abelianization.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local

open Filter Topology Multiplicative

class LocalKW : Prop where
  kw (q : Nat.Primes) (g : GQp q) :
    g ∈ inertia q → cyc q g = 1 →
    g ∈ (commutator (GQp q)).topologicalClosure

variable (q : Nat.Primes)

abbrev AbCoords := Multiplicative ZHat × ℤ_[q]ˣ

def abCoord : GQp q →* AbCoords q := (absDegree q).prod (cyc q)

lemma continuous_abCoord : Continuous (abCoord q) :=
  (continuous_absDegree q).prodMk (continuous_cyc q)

lemma absDegree_Frob : absDegree q (Frob q) = ofAdd 1 := by
  have := isGeoFrob_abs_iff.mp (isGeoFrob_Frob q)
  rwa [map_inv, ofAdd_neg, inv_inj] at this

lemma abCoord_Frob : abCoord q (Frob q) = (ofAdd 1, 1) :=
  Prod.ext (absDegree_Frob q) (cyc_Frob q)

lemma abCoord_surjective : Function.Surjective (abCoord q) := by
  rintro ⟨n, x⟩
  obtain ⟨g, hg⟩ := absDegree_surjective q n
  obtain ⟨i, hi, he⟩ := cyc_inertia_surjective q ((cyc q g)⁻¹ * x)
  refine ⟨g*i, Prod.ext ?_ ?_⟩
  · exact (map_mul (absDegree q) _ _).trans (by rw [hg, absDegree_eq_one.mpr hi, mul_one])
  · exact (map_mul (cyc q) _ _).trans (by rw [he, mul_inv_cancel_left])

lemma abCoord_quotient : IsQuotientMap (abCoord q) :=
  (continuous_abCoord q).isClosedMap.isQuotientMap (continuous_abCoord q) (abCoord_surjective q)

def abArt : ℚ_[q]ˣ →* AbCoords q where
  toFun x := (ofAdd (x.val.valuation : ZHat), (unitPart q x)⁻¹)
  map_one' := by simp
  map_mul' x y := by simp [Padic.valuation_mul x.ne_zero y.ne_zero]; exact mul_comm ..

lemma continuous_abArt : Continuous (abArt q) :=
  ((continuous_of_discreteTopology (f := fun n : ℤ => ofAdd (n : ZHat))).comp
    continuous_valuation).prodMk (continuous_unitPart q).inv

variable {q}

lemma isArt_iff_abCoord (x : ℚ_[q]ˣ) (g : GQp q) : IsArt q x g ↔ abCoord q g = abArt q x := by
  rw [isArt_iff_pair, Prod.ext_iff]
  refine and_congr ?_ Iff.rfl
  change _ ↔ absDegree q g = ofAdd (x.val.valuation : ZHat)
  rw [← map_zpow, ← mul_inv_mem_inertia_iff, ← absDegree_eq_one, map_mul, map_inv,
    mul_inv_eq_one, map_zpow, absDegree_Frob, ← ofAdd_zsmul, zsmul_eq_mul, mul_one]

lemma abCoord_art (x : ℚ_[q]ˣ) : abCoord q (art q x) = abArt q x :=
  (isArt_iff_abCoord ..).mp (isArt_art x)

lemma abArt_unitIn (x : ℤ_[q]ˣ) : abArt q (unitIn q x) = (1, x⁻¹) := by
  simp [abArt]

lemma abArt_primeElt : abArt q (primeElt q) = (ofAdd 1, 1) := by simp [abArt]

lemma abArt_denseRange (q : Nat.Primes) : DenseRange (abArt q) := by
  rintro ⟨n, x⟩
  refine (show DenseRange (fun n : ℕ => ofAdd (n : ZHat)) from ZHat.denseRange_natCast).induction_on n
    (isClosed_closure.preimage (continuous_id.prodMk continuous_const)) ?_
  intro k
  refine subset_closure ⟨primeElt q ^ k * unitIn q x⁻¹, ?_⟩
  rw [map_mul, map_pow, abArt_primeElt, abArt_unitIn]
  simp [← ofAdd_nsmul]

section KW
variable [LocalKW]

lemma ker_abCoord (q : Nat.Primes) :
    (abCoord q).ker = (commutator (GQp q)).topologicalClosure := by
  apply le_antisymm
  · intro g hg
    rw [MonoidHom.mem_ker, Prod.ext_iff] at hg
    exact LocalKW.kw q g (absDegree_eq_one.mp hg.1) hg.2
  · exact Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker _)
      (isClosed_eq (continuous_abCoord q) continuous_const)

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [T2Space A]

lemma exists_abChar {χ : GQp q →* A} (hc : Continuous χ) :
    ∃ θ : AbCoords q →* A, Continuous θ ∧ θ.comp (abCoord q) = χ := by
  have hk : (abCoord q).ker ≤ χ.ker := by
    rw [ker_abCoord]
    exact Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker _)
      (isClosed_eq hc continuous_const)
  obtain ⟨θ, hθ⟩ := ((abCoord q).liftOfSurjective
    (abCoord_surjective q)).symm.surjective ⟨χ, hk⟩
  have he : θ.comp (abCoord q) = χ := congrArg Subtype.val hθ
  subst χ
  exact ⟨θ, (abCoord_quotient q).continuous_iff.mpr hc, rfl⟩

lemma exists_artChar {χ : GQp q →* A} (hc : Continuous χ) :
    ∃ θ : ℚ_[q]ˣ →* A, Continuous θ ∧ ∀ x g, IsArt q x g → χ g = θ x := by
  obtain ⟨θ, hc', rfl⟩ := exists_abChar hc
  exact ⟨θ.comp (abArt q), hc'.comp (continuous_abArt q),
    fun x g ha ↦ congrArg θ ((isArt_iff_abCoord x g).mp ha)⟩

lemma char_art_ext {χ ψ : GQp q →* A} (hc : Continuous χ) (hp : Continuous ψ)
    (h : ∀ x, χ (art q x) = ψ (art q x)) : χ = ψ := by
  obtain ⟨χ, hc', rfl⟩ := exists_abChar hc
  obtain ⟨ψ, hp', rfl⟩ := exists_abChar hp
  refine MonoidHom.ext fun g ↦ ?_
  change χ (abCoord q g) = ψ (abCoord q g)
  refine (abArt_denseRange q).induction_on (abCoord q g)
    (isClosed_eq hc' hp') ?_
  simpa [abCoord_art] using h

lemma exists_cyc_inertia_char {χ : GQp q →* A} (hc : Continuous χ) :
    ∃ θ : ℤ_[q]ˣ →* A, Continuous θ ∧ ∀ g ∈ inertia q, χ g = θ (cyc q g) := by
  obtain ⟨θ, hc', rfl⟩ := exists_abChar hc
  refine ⟨θ.comp (MonoidHom.inr _ _), hc'.comp (continuous_const.prodMk continuous_id),
    fun g hg ↦ ?_⟩
  exact congrArg θ (Prod.ext (absDegree_eq_one.mpr hg) rfl)

end KW

def fpart (q : Nat.Primes) : GQp q →* GQp q :=
  (ZHat.powHom (Frob q)).comp (absDegree q)

lemma continuous_fpart : Continuous (fpart q) :=
  (ZHat.continuous_powHom _).comp (continuous_absDegree _)

lemma absDegree_fpart (g : GQp q) : absDegree q (fpart q g) = absDegree q g := by
  let n := (absDegree q g).toAdd
  change absDegree q (ZHat.pow (Frob q) n) = ofAdd n
  refine ZHat.denseRange_natCast.induction_on n
    (isClosed_eq ((continuous_absDegree q).comp (ZHat.continuous_pow.comp
      (continuous_const.prodMk continuous_id))) continuous_id) ?_
  simp [map_pow, absDegree_Frob, ← ofAdd_nsmul]

def ipart (q : Nat.Primes) (g : GQp q) : inertia q :=
  ⟨g * (fpart q g)⁻¹, absDegree_eq_one.mp (by simp [absDegree_fpart])⟩

lemma continuous_ipart : Continuous (ipart q) :=
  (continuous_id.mul continuous_fpart.inv).subtype_mk _

lemma ipart_coe (g : inertia q) : ipart q g = g := by
  ext
  simp [ipart, fpart, absDegree_eq_one.mpr g.prop]

lemma ipart_Frob : ipart q (Frob q) = 1 := by
  ext
  simp [ipart, fpart, absDegree_Frob]

lemma exists_ext_inertia {A : Type*} [Group A] [TopologicalSpace A]
    (χ : inertia q →* A) (hc : Continuous χ)
    (h : ∀ (s : GQp q) (g g' : inertia q), (g' : GQp q) = s * g * s⁻¹ → χ g' = χ g) :
    ∃ θ : GQp q →* A, Continuous θ ∧ (∀ g : inertia q, θ g = χ g) ∧ θ (Frob q) = 1 := by
  refine ⟨⟨⟨χ ∘ ipart q, ?_⟩, ?_⟩, hc.comp continuous_ipart, fun g ↦ congrArg χ (ipart_coe g),
    (congrArg χ ipart_Frob).trans (map_one _)⟩
  · exact (congrArg χ (ipart_coe 1)).trans (map_one _)
  · intro g k
    have := h (fpart q g) (ipart q k) ((ipart q g)⁻¹ * ipart q (g*k)) (by
      simp [ipart]
      group)
    rw [map_mul, map_inv] at this
    exact (inv_mul_eq_iff_eq_mul).mp this

lemma exists_cyc_inertia_char' [LocalKW] {A : Type*} [CommGroup A] [TopologicalSpace A] [T2Space A]
    (χ : inertia q →* A) (hc : Continuous χ)
    (h : ∀ (s : GQp q) (g g' : inertia q), (g' : GQp q) = s * g * s⁻¹ → χ g' = χ g) :
    ∃ θ : ℤ_[q]ˣ →* A, Continuous θ ∧ ∀ g : inertia q, χ g = θ (cyc q g) := by
  obtain ⟨ψ, hp, he, -⟩ := exists_ext_inertia χ hc h
  obtain ⟨θ, hθ, he'⟩ := exists_cyc_inertia_char hp
  exact ⟨θ, hθ, fun g ↦ (he g).symm.trans (he' g g.prop)⟩

section
variable {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A]

def unramChar (q : Nat.Primes) (x : A) : GQp q →* A :=
  (ZHat.powHom x).comp (absDegree q)

lemma continuous_unramChar (x : A) : Continuous (unramChar q x) :=
  (ZHat.continuous_powHom _).comp (continuous_absDegree q)

lemma unramChar_Frob (x : A) : unramChar q x (Frob q) = x := by
  simp [unramChar, absDegree_Frob]

lemma unramChar_inertia (x : A) {g : GQp q} (hg : g ∈ inertia q) :
    unramChar q x g = 1 :=
  (congrArg _ (absDegree_eq_one.mpr hg)).trans (map_one (ZHat.powHom x))

end

lemma dense_Frob (q : Nat.Primes) :
    Dense {g | ∃ n : ℤ, ∃ i ∈ inertia q, Frob q ^ n * i = g} := by
  apply (unram_factor_dense (isGeoFrob_Frob q)).mono
  rintro _ ⟨n, i, hi, rfl⟩
  exact ⟨-n, i, hi, by simp⟩

lemma local_hom_ext {A : Type*} [Group A] [TopologicalSpace A] [T2Space A]
    {χ ψ : GQp q →* A} (hc : Continuous χ) (hp : Continuous ψ)
    (hf : χ (Frob q) = ψ (Frob q)) (hi : ∀ i ∈ inertia q, χ i = ψ i) :
    χ = ψ := by
  refine MonoidHom.ext fun g ↦ closure_minimal ?_ (isClosed_eq hc hp) (dense_Frob q g)
  rintro _ ⟨n, i, hii, rfl⟩
  simp [hf, hi i hii]

end OAI.NumberTheory.Transcendence.Modularity
