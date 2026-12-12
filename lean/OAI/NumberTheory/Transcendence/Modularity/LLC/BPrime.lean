module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BSpec

/-! Vertical prime at ordinary points. -/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

section
open RingHom

variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
  {f : R →+* S} [IsLocalHom f]

/-- As in RingHom.fiber in Geo.Smooth.RegularSmooth. -/
lemma regular_fiber [IsLocalRing R] (h : f.FormallySmooth) (ft : f.EssFiniteType) :
    IsRegularLocalRing (S ⧸ (maximalIdeal R).map f) := by
  have : IsLocalRing (S ⧸ (maximalIdeal R).map f) :=
    quotient_of_ne_top _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top (map_maximalIdeal_le f))
  let g : ResidueField R →+* S ⧸ (maximalIdeal R).map f := Ideal.quotientMap _ f Ideal.le_comap_map
  obtain ⟨x,hx⟩ := h.exists_chart ft
  have hg : g.FormallySmooth := (hx.baseQuotient _).formallySmooth
  exact hg.isRegularLocalRing (EssFiniteType.of_comp (residue R)
    (ft.comp (FiniteType.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective).essFiniteType))

lemma prime_uniformizer [IsDomain R] [IsDiscreteValuationRing R]
    (h : f.FormallySmooth) (ft : f.EssFiniteType)
    {π : R} (hπ : maximalIdeal R = Ideal.span {π}) : Prime (f π) := by
  have hn : π ≠ 0 := by
    intro he
    exact IsDiscreteValuationRing.not_isField R
      (isField_iff_maximalIdeal_eq.mpr (by rw [hπ,he]; simp))
  let := f.toAlgebra
  have : IsLocalHom (algebraMap R S) := ‹IsLocalHom f›
  have : Algebra.FormallySmooth R S := h
  have : Algebra.EssFiniteType R S := ft
  have := Algebra.FormallySmooth.flat_of_local R S
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hi : f π ≠ 0 := (map_ne_zero_iff f (FaithfulSMul.algebraMap_injective R S)).mpr hn
  have := regular_fiber h ft
  have := (Ideal.Quotient.isDomain_iff_prime _).mp
    (IsRegularLocalRing.isDomain (S ⧸ (maximalIdeal R).map f))
  rwa [hπ, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_prime hi] at this

end

open Arith.Local

variable {q : Nat.Primes} {m : Lvl}

lemma snd_volume_spInc (x : special q m) :
    Fiber.snd _ (UR q) (Fiber.xmap (UR q) (volume m) (spInc q m x)) = closedPoint (UR q) := by
  have h : Fiber.snd _ _ (spInc q m x) = closedPoint (UR q) := by
    have : spInc q m x ∈ Set.range (spInc q m) := Set.mem_range_self _
    rw [spInc, Fiber.range_base_closed] at this
    exact this
  rw [← Scheme.Hom.comp_apply, Fiber.xmap, Fiber.map_snd, Sp.map_id, Category.comp_id, h]

lemma prime_whole [StrataSpec.GoodLaw] (hm : Safe q m)
    {x : special q m} (hx : x ∈ ordinary q m) :
    Prime ((whole q m).germOs ⊤ (spInc q m x) trivial
      ((Fiber.xmap (UR q) (volume m)).appTop.hom (Vol.unif q m (UR q)))) := by
  have h := smooth_whole hm (x := spInc q m x)
    (.inr (by rw [← Set.mem_preimage, preimage_wholeSS]; exact hx))
  let y := Fiber.xmap (UR q) (volume m) (spInc q m x)
  have he : (Fiber.snd _ _ y).asIdeal = Ideal.span {((q : ℕ) : UR q)} := by
    rw [show Fiber.snd _ _ y = _ from snd_volume_spInc x]
    exact maximalIdeal_UR q
  obtain ⟨_,_⟩ := Vol.fiber_special y q he
  have := prime_uniformizer h.formal h.fpAt.essFiniteType (Vol.unif_maximal y q he)
  exact (congrArg Prime ((Fiber.xmap (UR q) (volume m)).mapOs_germOs
    ⊤ (spInc q m x) trivial (Vol.unif q m (UR q)))).mp this

end OAI.NumberTheory.Transcendence.Modularity.LLC
