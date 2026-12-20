module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalClass

import OAI.NumberTheory.Transcendence.Geo.Ideal.Vanishing

/-!
# Restriction to opens

On primes: if origin in open, pulls to prime; otherwise zero.
In particular a prime class vanishes off its support.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u v w

variable {k E : Type} [Field k] [Field E]
variable {X Y : SchFT k}

lemma SQP.prime [CycleIntersection] (hx : SQP X) : PrimeFieldLaw X :=
  CycleIntersection.field _ hx.1 hx.2

lemma SP.prime [CycleIntersection] (hx : SP X) : PrimeFieldLaw X :=
  hx.sqp.prime

section

variable [CycleIntersection]

open Scheme.IdealSheafData

lemma K0.pull_prime_open (hx : SQP X) (hy : SQP Y) (f : X ⟶ Y)
    [IsOpenImmersion f.hom] (x : X.X) :
    K0.pull f.hom (K0.prime (f.hom x)) = K0.prime x := by
  unfold K0.prime
  rw [hy.prime.pull_flat hx.prime.regular f.hom inferInstance]
  unfold pointIdeal
  rw [comap_vanishingIdeal_of_open]
  congr 2
  apply SetLike.coe_injective
  change f.hom ⁻¹' closure {f.hom x} = closure {x}
  rw [f.hom.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]

lemma K0.pull_prime_zero (hx : SQP X) (hy : SQP Y) (f : X ⟶ Y)
    [IsOpenImmersion f.hom] {y : Y.X} (h : y ∉ Set.range f.hom) :
    K0.pull f.hom (K0.prime y) = 0 := by
  have e : (pointIdeal y).comap f.hom = ⊤ := by
    rw [← support_eq_bot_iff, support_comap, support_pointIdeal]
    refine bot_unique fun x hx => False.elim (h ?_)
    have hy : y ⤳ f.hom x := specializes_iff_mem_closure.mpr hx
    exact hy.mem_open f.hom.isOpenEmbedding.isOpen_range (Set.mem_range_self _)
  rw [K0.prime, hy.prime.pull_flat hx.prime.regular f.hom inferInstance, e, K0.closed_top]

namespace Coh

variable {H : Coh.{u} k E} {c : H.C1}

namespace PowerLaw

variable {good : SchFT k → Prop}

lemma prime_open (g : H.PowerLaw c good) (le : good ≤ SQP)
    (hx : good X) (hy : good Y) (f : X ⟶ Y)
    [IsOpenImmersion f.hom] (x : X.X) :
    H.pullTotal f (H.prime c Y (f.hom x)) = H.prime c X x := by
  have h := coheight_eq X x
  have h' : Order.coheight (f.hom x) = cod X x :=
    (coheight_eq_of_isOpenImmersion f.hom).trans h
  rw [H.prime_eq_ch c _ _ h', pullTotal_incl, g.pull_ch hx hy,
    K0.pull_prime_open (le _ hx) (le _ hy), H.prime_eq_ch c _ _ h]

lemma prime_zero (g : H.PowerLaw c good) (le : good ≤ SQP)
    (hx : good X) (hy : good Y) (f : X ⟶ Y)
    [IsOpenImmersion f.hom] {y : Y.X} (h : y ∉ Set.range f.hom) :
    H.pullTotal f (H.prime c Y y) = 0 := by
  rw [H.prime_eq_ch c _ _ (coheight_eq Y y), pullTotal_incl, g.pull_ch hx hy,
    K0.pull_prime_zero (le _ hx) (le _ hy) f h, map_zero, map_zero]

end PowerLaw

namespace BundleFormula

variable [ChernIdentities.{u}] (g : H.BundleFormula c SP)
include g

lemma prime_open (hx : SP X) (hy : SP Y) (f : X ⟶ Y)
    [IsOpenImmersion f.hom] (x : X.X) :
    H.pullTotal f (H.prime c Y (f.hom x)) = H.prime c X x :=
  g.splitting.power.prime_open (fun _ => SP.sqp) hx hy f x

lemma prime_zero (hx : SP X) (hy : SP Y) (f : X ⟶ Y)
    [IsOpenImmersion f.hom] {y : Y.X} (h : y ∉ Set.range f.hom) :
    H.pullTotal f (H.prime c Y y) = 0 :=
  g.splitting.power.prime_zero (fun _ => SP.sqp) hx hy f h

end BundleFormula

end Coh

end

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
