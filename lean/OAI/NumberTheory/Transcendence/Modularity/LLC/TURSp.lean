module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.TUR
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TFiber

/-!
# Maps between fibers

Use `Fiber.base X R S : Fiber X S ⟶ Fiber X R` for base-change
along `algebraMap R S`. And `Fiber.gal X R g` (right action, or
left action on cohomology).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Arith.Local

namespace Fiber

variable (X : Scheme.{0}) (R S T : Type) [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T]

abbrev base : Fiber X S ⟶ Fiber X R :=
  bmap X (algebraMap R S)

@[reassoc] lemma base_base [IsScalarTower R S T] :
    base X S T ≫ base X R S = base X R T := by
  rw [base, base, base, IsScalarTower.algebraMap_eq R S T, bmap_comp]

@[reassoc] lemma xmap_base {X Y : Scheme.{0}} (f : X ⟶ Y) :
    xmap S f ≫ base Y R S = base X R S ≫ xmap R f :=
  (xmap_bmap ..).trans (bmap_xmap ..).symm

variable {q : Nat.Primes} [MulSemiringAction (GQp q) R] [MulSemiringAction (GQp q) S]

abbrev gal (g : GQp q) : Fiber X R ⟶ Fiber X R :=
  bmap X (gMap R g)

@[simp] lemma gal_one : gal X R (1 : GQp q) = 𝟙 _ := by simp [gal, bmap]

@[reassoc] lemma gal_mul (g h : GQp q) :
    gal X R (g*h) = gal X R g ≫ gal X R h := by rw [gal, gMap_mul, bmap_comp]

@[reassoc] lemma base_gal [GMapCompatible q R S] (g : GQp q) :
    base X R S ≫ gal X R g = gal X S g ≫ base X R S := by
  rw [base, gal, gal, ← bmap_comp, ← bmap_comp, algebraMap_gMap]

@[reassoc] lemma xmap_gal {X Y : Scheme.{0}} (f : X ⟶ Y) (g : GQp q) :
    xmap R f ≫ gal Y R g = gal X R g ≫ xmap R f :=
  (xmap_bmap ..).trans (bmap_xmap ..).symm

instance (g : GQp q) : IsIso (gal X R g) :=
  ⟨gal X R g⁻¹, by rw [← gal_mul, mul_inv_cancel, gal_one],
    by rw [← gal_mul, inv_mul_cancel, gal_one]⟩

lemma gal_ofPt [IsLocalRing R] (g : GQp q) (x : X.pt R) :
    gal X R g (ofPt x) = ofPt (x.map (gMap R g⁻¹)) :=
  bmap_equiv_ofPt (gAct R g) _

lemma gal_inertia_UR {g : GQp q} (h : g ∈ inertia q) :
    gal X (UR q) g = 𝟙 _ := by rw [gal, gMap_inertia_UR h, bmap, map_id]

lemma gal_inertia_UrFrac {g : GQp q} (h : g ∈ inertia q) :
    gal X (UrFrac q) g = 𝟙 _ := by rw [gal, gMap_inertia_UrFrac h, bmap, map_id]

lemma gal_inertia_kBar {g : GQp q} (h : g ∈ inertia q) :
    gal X (kBar q) g = 𝟙 _ := by rw [gal, gMap_inertia_kBar h, bmap, map_id]

end Fiber

variable (q : Nat.Primes)

instance : IsOpenImmersion (Sp.map (algebraMap (UR q) (UrFrac q))) :=
  .of_isLocalization (q.val : UR q)

instance : IsOpenImmersion (Sp.map (algebraMap (OBar q) (Qpbar q))) :=
  .of_isLocalization (q.val : OBar q)

instance : IsClosedImmersion (Sp.map (algebraMap (UR q) (kBar q))) :=
  .spec_of_surjective _ (surjective_UR_kBar q)

instance : IsClosedImmersion (Sp.map (algebraMap (OBar q) (kBar q))) :=
  .spec_of_surjective _ IsLocalRing.residue_surjective

namespace Fiber

open IsLocalRing

lemma range_bmap (X : Scheme.{0}) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    Set.range (bmap X f) = snd X R ⁻¹' Set.range (Sp.map f) := by
  -- As in Geo.Point.ClosedRep.
  let h := isPullback_bmap X f
  rw [← Scheme.Pullback.range_fst, ← h.isoPullback_inv_fst]
  exact (h.isoPullback.inv.surjective.range_comp _).symm

lemma range_base_closed (X : Scheme.{0}) (R S : Type) [CommRing R] [IsLocalRing R]
    [Field S] [Algebra R S] [IsLocalHom (algebraMap R S)] :
    Set.range (base X R S) = snd X R ⁻¹' {closedPoint R} := by
  rw [base, range_bmap]
  congr 1
  refine Set.range_eq_singleton fun p => ?_
  obtain rfl : p = closedPoint S := Subsingleton.elim ..
  exact comap_closedPoint (algebraMap R S)

lemma mem_prime_iff_closedPoint (K : Type) [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[q] K] (x : Sp (integers K)) :
    (q.val : integers K) ∈ x.asIdeal ↔ x = closedPoint _ := by
  constructor
  · intro h
    apply PrimeSpectrum.ext
    refine le_antisymm (le_maximalIdeal x.isPrime.ne_top) ?_
    have hpos : 0 < ‖(q.val : integers K)‖ :=
      norm_pos_iff.mpr (p_int_ne_zero q K)
    intro z hz
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hpos (mem_maximalIdeal_iff_norm.mp hz)
    rw [← norm_pow] at hn
    exact x.isPrime.mem_of_pow_mem n (x.asIdeal.mem_of_dvd
      (dvd_iff_norm_le.mpr hn.le) h)
  · rintro rfl
    exact p_mem_maximalIdeal q K

lemma range_base_generic (X : Scheme.{0}) (K : Type) [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[q] K] :
    Set.range (base X (integers K) K) = snd X (integers K) ⁻¹' ({closedPoint _}ᶜ) := by
  rw [base, range_bmap]
  congr 1
  have := away_integers q K
  exact (PrimeSpectrum.localization_away_comap_range K (q.val : integers K)).trans
    (Set.ext fun x => not_congr (mem_prime_iff_closedPoint q K x))

lemma compl_range_base_UR (X : Scheme.{0}) :
    (Set.range (base X (UR q) (kBar q)))ᶜ = Set.range (base X (UR q) (UrFrac q)) := by
  rw [range_base_closed, range_base_generic q]
  rfl

instance : IsLocalHom (algebraMap (OBar q) (kBar q)) :=
  .of_surjective _ residue_surjective

lemma compl_range_base_OBar (X : Scheme.{0}) :
    (Set.range (base X (OBar q) (kBar q)))ᶜ = Set.range (base X (OBar q) (Qpbar q)) := by
  rw [range_base_closed, range_base_generic q]
  rfl

end Fiber

end OAI.NumberTheory.Transcendence.Modularity.LLC
