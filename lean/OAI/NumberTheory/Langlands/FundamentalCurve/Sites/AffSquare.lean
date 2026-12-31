module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.BasicCover
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

open Limits

variable {k : Type} [CommRing k] {X Y Z P : Aff k}

/-- Algebra structure via an affine map. -/
abbrev affAlg (f : X ⟶ Y) : Algebra Y.unop X.unop := (coeff f).toRingHom.toAlgebra

theorem affTower (f : X ⟶ Y) (g : Y ⟶ Z) (p : X ⟶ Z) (h : p = f ≫ g) :
    let _ := affAlg f
    let _ := affAlg g
    let _ := affAlg p
    IsScalarTower Z.unop Y.unop X.unop := by
  subst p
  intro _ _ _
  exact IsScalarTower.of_algebraMap_eq' rfl

theorem affTower_base (f : X ⟶ Y) :
    let _ := affAlg f
    IsScalarTower k Y.unop X.unop := by
  intro _
  exact IsScalarTower.of_algebraMap_eq (fun a => ((coeff f).commutes a).symm)

variable {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Pullback square iff pushout on coordinate rings. -/
theorem isPullback_iff_ring :
    IsPullback p q f g ↔
    IsPushout (CommRingCat.ofHom (coeff f).toRingHom)
      (CommRingCat.ofHom (coeff g).toRingHom) (CommRingCat.ofHom (coeff p).toRingHom)
      (CommRingCat.ofHom (coeff q).toRingHom) := by
  let F := ((commAlgCatEquivUnder (CommRingCat.of k)).functor ⋙ Under.forget _)
  constructor
  · intro h
    exact h.unop.flip.map F
  · intro h
    suffices IsPushout f.unop g.unop p.unop q.unop from this.flip.op
    exact .of_map F (F.map_injective (by rw [F.map_comp, F.map_comp]; exact h.w)) h

theorem isPullback_iff_algebra (w : p ≫ f = q ≫ g) :
    let _ := affAlg p
    let _ := affAlg q
    let _ := affAlg f
    let _ := affAlg g
    let _ := affAlg (p ≫ f)
    let _ := affTower p f _ rfl
    let _ := affTower q g _ w
    IsPullback p q f g ↔ Algebra.IsPushout Z.unop X.unop Y.unop P.unop := by
  intro _ _ _ _ _ _ _
  exact isPullback_iff_ring.trans (CommRingCat.isPushout_iff_isPushout (R := Z.unop)
    (R' := X.unop) (S := Y.unop) (S' := P.unop))

theorem isPushout_algebra (h : IsPullback p q f g) :
    let _ := affAlg p
    let _ := affAlg q
    let _ := affAlg f
    let _ := affAlg g
    let _ := affAlg (p ≫ f)
    let _ := affTower p f _ rfl
    let _ := affTower q g _ h.w
    Algebra.IsPushout Z.unop X.unop Y.unop P.unop :=
  (isPullback_iff_algebra h.w).mp h

/-- Given `h : IsPullback p q f g`, introduce the `affAlg` instances (diagonal via `p ≫ f`)
and scalar tower and pushout instances. -/
scoped macro "affine_pushout" p:term:max q:term:max f:term:max g:term:max h:term:max : tactic =>
  `(tactic|
    (let := affAlg $p
     let := affAlg $q
     let := affAlg $f
     let := affAlg $g
     let := affAlg ($p ≫ $f)
     have := affTower $p $f _ rfl
     have := affTower $q $g _ ($h).w
     have := isPushout_algebra $h))

theorem PositiveFree.baseChange (hg : PositiveFree g) (h : IsPullback p q f g) :
    PositiveFree p := by
  affine_pushout p q f g h
  obtain ⟨n, ⟨b⟩⟩ := hg
  exact ⟨n, ⟨(b.baseChange X.unop).map
    (Algebra.IsPushout.equiv Z.unop X.unop Y.unop P.unop).toLinearEquiv⟩⟩

theorem IsPrincipal.baseChange {a : Z.unop} (hg : IsPrincipal g a) (h : IsPullback p q f g) :
    IsPrincipal p (coeff f a) := by
  affine_pushout p q f g h
  change IsLocalization (Submonoid.powers a) Y.unop at hg
  change IsLocalization (Submonoid.powers (algebraMap Z.unop X.unop a)) P.unop
  rw [← Submonoid.map_powers]
  exact (Algebra.isLocalization_iff_isPushout (T := X.unop) _ Y.unop).mpr inferInstance

theorem IsFlatMap.baseChange (hg : IsFlatMap g) (h : IsPullback p q f g) :
    IsFlatMap p := by
  affine_pushout q p g f h.flip
  exact RingHom.Flat.isStableUnderBaseChange Z.unop Y.unop X.unop P.unop hg

theorem PositiveFree.flat (hg : PositiveFree g) : IsFlatMap g := by
  let := affAlg g
  obtain ⟨_, ⟨b⟩⟩ := hg
  have := Module.Free.of_basis b
  exact inferInstanceAs (Module.Flat Z.unop Y.unop)

theorem IsPrincipal.flat {a : Z.unop} (hg : IsPrincipal g a) : IsFlatMap g := by
  let := affAlg g
  change IsLocalization (Submonoid.powers a) Y.unop at hg
  exact IsLocalization.flat Y.unop (Submonoid.powers a)

@[simp] theorem IsFlatMap.id (X : Aff k) : IsFlatMap (𝟙 X) :=
  RingHom.Flat.id X.unop

theorem IsFlatMap.comp {f : X ⟶ Y} (hf : IsFlatMap f) (hg : IsFlatMap g) :
    IsFlatMap (f ≫ g) := RingHom.Flat.comp hg hf

variable {ι : Type*} {U V : ι → Aff k} {p : ∀ i, V i ⟶ X} {q : ∀ i, V i ⟶ U i}
  {g : ∀ i, U i ⟶ Z}

theorem PrincipalCover.baseChange (hg : PrincipalCover g)
    (h : ∀ i, IsPullback (p i) (q i) f (g i)) : PrincipalCover p := by
  obtain ⟨a, ha, h'⟩ := hg
  refine ⟨coeff f ∘ a, ?_, fun i => (h' i).baseChange (h i)⟩
  rw [Set.range_comp, ← Ideal.map_span, ha, Ideal.map_top]

theorem AffBasic.baseChange (hg : AffBasic g)
    (h : ∀ i, IsPullback (p i) (q i) f (g i)) : AffBasic p := by
  rcases hg with h' | ⟨hu, h'⟩
  · exact .inl (h'.baseChange h)
  · exact .inr ⟨hu, fun i => (h' i).baseChange (h i)⟩

theorem PrincipalCover.flat (hg : PrincipalCover g) (i : ι) : IsFlatMap (g i) := by
  obtain ⟨_, _, h⟩ := hg
  exact (h i).flat

theorem AffBasic.flat (hg : AffBasic g) (i : ι) : IsFlatMap (g i) := by
  rcases hg with h | ⟨_, h⟩
  · exact h.flat i
  · exact (h i).flat

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
