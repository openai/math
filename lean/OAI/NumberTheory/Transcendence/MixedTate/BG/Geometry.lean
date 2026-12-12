module

public import OAI.NumberTheory.Transcendence.MixedTate.BG.Aff
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Geometric lemmas

Square and Galois cover properties at the Scheme level.
Note that the `Gal` predicate is deliberately a bit more general
than a genuine torsor: indexed operators take any point in a fibre
to any other uniquely, but are not themselves required to be invertible.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.BG

open CategoryTheory Limits AlgebraicGeometry

variable {k : Type} [Field k] {R S : Type} [CommRing R] [CommRing S]

namespace Aff

theorem toD_open (a : R) : IsOpenImmersion (Sp.map (toD a)) :=
  IsOpenImmersion.of_isLocalization a

theorem toD_mem (a : R) (x : PrimeSpectrum R) :
    x ∈ Set.range (Sp.map (toD a)) ↔ a ∉ x.asIdeal :=
  Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range _ a) x

theorem pb_open {A B U V : Scheme} {g : V ⟶ U} {j : V ⟶ B}
    {i : U ⟶ A} {f : B ⟶ A} [IsOpenImmersion i] [IsOpenImmersion j]
    (w : g ≫ i = j ≫ f) (c : ∀ y : B, f y ∈ Set.range i → y ∈ Set.range j) :
    IsPullback g j i f := by
  refine .mk' w (fun _ _ _ _ h => (cancel_mono j).mp h) ?_
  intro T a b h
  have r : Set.range b ⊆ Set.range j := Set.range_subset_iff.mpr fun x =>
    c _ ⟨a x, by rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]⟩
  refine ⟨_, (cancel_mono i).mp ?_, IsOpenImmersion.lift_fac j b r⟩
  rw [Category.assoc, w, h, ← Category.assoc, IsOpenImmersion.lift_fac]

end Aff

namespace Patch

theorem i_open (p : Patch k) : IsOpenImmersion p.i.sp.base.hom := Aff.toD_open p.a
theorem j_open (p : Patch k) : IsOpenImmersion p.j.sp.base.hom := Aff.toD_open p.b
theorem f_et (p : Patch k) : Etale p.f.sp.base.hom := (Aff.etale_sp _).mpr p.nis.et

theorem pb (p : Patch k) :
    IsPullback p.g.sp.base.hom p.j.sp.base.hom p.i.sp.base.hom p.f.sp.base.hom := by
  have := p.i_open
  have := p.j_open
  refine Aff.pb_open (congrArg (fun f => f.base.hom) p.sp_sq) ?_
  intro y h
  exact (Aff.toD_mem p.b y).mpr ((Aff.toD_mem p.a _).mp h)

theorem outside (p : Patch k) {K : Type} [Field K] (x : Sp K ⟶ p.A.sp.X)
    (h : ¬∃ z, z ≫ p.i.sp.base.hom = x) :
    ∃! y, y ≫ p.f.sp.base.hom = x := by
  have a : Sp.pre x p.a = 0 := by
    by_contra n
    obtain ⟨g, e⟩ := viaD (isUnit_iff_ne_zero.mpr n)
    apply h
    exact ⟨Sp.map g, (Sp.map_comp ..).symm.trans ((congrArg Sp.map e).trans (Sp.map_pre x))⟩
  obtain ⟨l, c, u⟩ := p.nis.lift _ a
  refine ⟨Sp.map l, (Sp.map_comp ..).symm.trans ((congrArg Sp.map c).trans (Sp.map_pre x)), ?_⟩
  intro y e
  have w : Sp.pre y = l := u _ (Aff.sp_injective (by rw [Sp.map_comp, Sp.map_pre, Sp.map_pre]; exact e))
  rw [← w, Sp.map_pre]

end Patch

namespace GalCover

theorem f_et (p : GalCover k) : Etale p.f.sp.base.hom := (Aff.etale_sp _).mpr p.gal.et

theorem f_fin (p : GalCover k) : IsFinite p.f.sp.base.hom :=
  letI := p.f.hom.toAlgebra
  (IsFinite.SpecMap_iff _).mpr p.gal.freeSplit.finite

theorem f_surj (p : GalCover k) : Surjective p.f.sp.base.hom :=
  letI := p.f.hom.toAlgebra
  have : Module.Finite p.A.R p.B.R := p.gal.freeSplit.finite
  have := (faithfulSMul_iff_algebraMap_injective p.A.R p.B.R).mpr p.gal.inj
  ⟨Algebra.IsIntegral.comap_surjective p.A.R p.B.R⟩

theorem transitive (p : GalCover k) [IsLocalRing R]
    (x y : Sp R ⟶ p.B.sp.X)
    (h : x ≫ p.f.sp.base.hom = y ≫ p.f.sp.base.hom) :
    ∃! i, x ≫ (p.σ i).sp.base.hom = y := by
  have c : (Sp.pre x).comp p.f.hom = (Sp.pre y).comp p.f.hom :=
    Aff.sp_injective (by rw [Sp.map_comp, Sp.map_pre, Sp.map_comp, Sp.map_pre]; exact h)
  obtain ⟨i, c, u⟩ := p.gal.transitive _ _ c
  refine ⟨i, ?_, fun j e => u j (Aff.sp_injective ?_)⟩
  · have := congrArg Sp.map c
    rw [Sp.map_comp, Sp.map_pre, Sp.map_pre] at this
    exact this
  · rw [Sp.map_comp, Sp.map_pre, Sp.map_pre]; exact e

end GalCover
end OAI.NumberTheory.Transcendence.MixedTate.BG
