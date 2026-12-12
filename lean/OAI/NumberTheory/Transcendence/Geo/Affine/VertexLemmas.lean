module

public import OAI.NumberTheory.Transcendence.Geo.Affine.PairInduction
public import OAI.NumberTheory.Transcendence.Geo.An.Set
public import OAI.NumberTheory.Transcendence.Geo.Betti.SubH
import OAI.NumberTheory.Transcendence.Geo.Point.ClosedRep

/-! # Rules for propagation from injective or surjective maps
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine

namespace PairVertex

open Betti SFT

variable {K : Type} [Field K] {s : K →+* ℂ} {F : Type} [Field F]
    {st : Stabilization s F} {P : PairVertex K → Prop}

lemma Arrow.id (st : Stabilization s F) (V : PairVertex K) :
    Arrow st V V LinearMap.id := by
  have h := Arrow.pull (st := st) V.i V.i (𝟙 _) (𝟙 _) (by simp) V.n V.t
  simpa only [id_an, relPullH_id] using h

namespace Propagates

variable (hp : Propagates st P) {V W : PairVertex K}

include hp

lemma of_inj {f} (a : Arrow st V W f) (hf : Function.Injective f) :
    P W → P V := by
  refine hp a (.id ..) (.id ..) (fun x => ⟨_,rfl⟩) ?_
  rintro x y he hy
  exact hf ((he.trans hy).trans (map_zero f).symm)

lemma of_surj {f} (a : Arrow st W V f) (hf : Function.Surjective f) :
    P W → P V := by
  refine hp (.id ..) a (.id ..) ?_ ?_
  · intro x
    obtain ⟨y,rfl⟩ := hf x
    exact ⟨y,rfl⟩
  · intro x y he hy
    change y = 0 at hy
    rw [hy, map_zero] at he
    exact he

open Set

/-- Propagate along a morphism into the ambient scheme if the new pair
works and subset-relative pullback is injective. -/
lemma of_subPull {A : SchFT K} (f : A ⟶ V.X)
    (hi : Function.Injective (subPull F (f.an (Sp.pt s))
      (mapsTo_preimage _ (V.X.anSet (Sp.pt s) (range V.i.hom))) V.n))
    (ha : ∀ {B : SchFT K} (j : B ⟶ A) [IsClosedImmersion j.hom],
      range j.hom = f.hom ⁻¹' range V.i.hom → P (of j V.n V.t)) :
    P V := by
  let z := Sp.pt s
  let T := V.X.anSet z (range V.i.hom)
  let j := Limits.pullback.fst f V.i
  let g := Limits.pullback.snd f V.i
  have sq : IsPullback j g f V.i := IsPullback.of_hasPullback _ _
  have : IsClosedImmersion j.hom :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_hom sq).flip
      V.closed
  have rj : range (j.an z) = f.an z ⁻¹' T :=
    j.range_an_eq z (range_hom_of_isPullback sq)
  refine hp.of_inj (.pull V.i j f g sq.w V.n V.t) ?_ (ha j (range_hom_of_isPullback sq))
  let e := subEquiv F (V.i.an z) T (V.i.isEmbedding_an z) (V.i.range_an z) V.n
  intro x y h
  apply e.symm.injective
  apply hi
  simp only [e]
  have k := subEquiv_symm_relPullH F _ _ (j.isEmbedding_an z) rj _ _
    (V.i.isEmbedding_an z) (V.i.range_an z) _ _ (an_comm z sq.w)
    (mapsTo_preimage (f.an z) T) (i := V.n)
  rw [← k x, ← k y]
  exact congrArg _ h

end Propagates

end PairVertex

end OAI.NumberTheory.Transcendence.TopAffine
