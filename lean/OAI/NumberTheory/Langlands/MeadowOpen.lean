module

public import OAI.NumberTheory.Langlands.MeadowIso
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flight
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Affine charts. -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {X Y : Space k}

set_option backward.isDefEq.respectTransparency.types false in
/-- Fiber of a principal open. -/
lemma aff_open_of_unit (f : X ⟶ Y)
    (hy : IsAffine Y)
    (inj : ∀ {A}, Function.Injective (f.app (A := A)))
    (cut : ∀ {A} (y : Y A), ∃ c : A, ∀ {B} (g : A ⟶ B),
      (∃ x, f.app x = Y.map g y) ↔ IsUnit (g c)) :
    IsAffine X ∧ OpenImm f := by
  obtain ⟨A,⟨e⟩⟩ := hy
  obtain ⟨c,hc⟩ := cut (e.hom.app (𝟙 _))
  simp only [← e.hom.naturality, Spec_map, Category.id_comp] at hc
  obtain ⟨x,hx⟩ := (hc (toAway c)).mpr (isUnit_toAway c)
  let m := ofPoint x
  have eq : m ≫ f = Spec.map (toAway c) ≫ e.hom := by
    apply ext_spec
    simpa [m] using hx

  have hm : OpenImm (m ≫ f) := eq.symm ▸ (openImm_toAway c).comp (OpenImm.of_isIso _)
  have : IsIso m := by
    rw [Space.isIso_iff_bijective]
    intro B
    constructor
    · have : Mono (m ≫ f) := hm.mono
      intro _ _ h
      exact app_injective (m ≫ f) (congrArg f.app h)
    intro z
    let g := e.inv.app (f.app z)
    have hxz : f.app z = e.hom.app g := by simp [g]
    obtain ⟨t,ht⟩ := exists_liftAway c g ((hc g).mp ⟨z,hxz⟩)
    refine ⟨t,inj ?_⟩
    rw [hxz, ← comp_app, eq, comp_app]
    exact congrArg e.hom.app ht
  refine ⟨⟨_,⟨asIso m⟩⟩,?_⟩
  simpa using ((OpenImm.of_isIso (inv m)).comp hm)

end OAI.NumberTheory.Langlands.AG


namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Increment

variable {R : Roster} {S : Shape R} {l : ℕ} [NeZero l]

private def stamp {A : R.Alg} (v : S.Full l → R.Coord A) : R.Coord A :=
  ∏ b : S.Block, ∏ e : b.Factors, (1 + low v b e).det

private lemma good_stamp {A : R.Alg} (v : S.Full l → R.Coord A) :
    Good v ↔ IsUnit (core.proj R.p A (stamp v)) := by
  have eq : Good v ↔ IsUnit (stamp v) := by
    rw [good_iff]
    simp [stamp, IsUnit.prod_iff, Matrix.isUnit_iff_isUnit_det]
  exact eq.trans ⟨fun h => h.map _,fun h => core.isUnit_of_proj _ h⟩

private lemma mapped_stamp {A B : R.Alg} (v : S.Full l → R.Coord A) (g : A ⟶ B) :
    Good ((core.map R.p g).hom.toRingHom ∘ v) ↔
      IsUnit (g (core.proj R.p A (stamp v))) := by
  let f := (core.map R.p g).hom.toRingHom
  have det (b : S.Block) e : f ((1 + low v b e).det) = (1 + low (f ∘ v) b e).det := by
    rw [RingHom.map_det,map_add,map_one]
    rfl
  have eq : f (stamp v) = stamp (f ∘ v) := by simp [stamp,det]
  rw [good_stamp, ← eq]
  exact iff_of_eq (congrArg IsUnit (ConcreteCategory.congr_hom (core.map_proj _ g) _))

lemma reed_open : IsAffine (S.atlas l) ∧ OpenImm (S.reed l) := by
  refine aff_open_of_unit _ (R.meadow_affine _) (fun h => reed_injective h) (fun v =>
    ⟨_,fun g => (reed_range _).trans (mapped_stamp v g)⟩)


lemma reeds_open (x : S.atlas l (baseAlg R.k)) : OpenImm (reeds x) :=
  (OpenImm.of_isIso _).comp reed_open.2

lemma loft_open : IsAffine (S.loft l) ∧ OpenImm (S.loftIncl l) := by
  refine aff_open_of_unit _ (R.meadow_affine _) (fun h => Subtype.ext h) ?_
  intro A v
  refine ⟨_,fun g => Iff.trans ?_ (mapped_stamp (pad v) g)⟩
  erw [map_pad]
  refine ⟨?_,fun h => ⟨⟨_,h⟩,rfl⟩⟩
  rintro ⟨x,hx⟩
  exact congrArg (fun y => Good (pad y)) hx ▸ x.2

instance : Space.IsPerfect R.p (S.loft l) := loft_open.2.isPerfect _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
