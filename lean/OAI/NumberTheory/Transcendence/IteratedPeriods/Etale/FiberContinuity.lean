module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.FiberExactness
public import OAI.NumberTheory.Transcendence.Deep.Et.CellCont
public import OAI.NumberTheory.Transcendence.Deep.Et.LocTower

/-!
# Étale exactness from strict local cohomology

Continuity expresses the cohomology of a strict localization as a filtered
colimit. Bijective restriction to its fiber yields pointwise exactness.
The same lifting and vanishing conditions pass to towers of strict bases.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open AlgebraicGeometry CategoryTheory Cell Spread

attribute [local irreducible] Along.pullHet Et.pull Et.post CxSh.sectionCx CxSh.god

section LocalizationContinuity

universe v
variable [EtCellContinuous.{v}] {R : Type v} [Ring R] {n : ℤ}
variable {S : Scheme.{0}} {x : S.GeomPt}
    {A : Cell (SFT S)} {B : Cell (SFT x.loc)}
    {b : Along B A x.locMap}

attribute [local implicit_reducible] WithTop.recTopCoe

private lemma exists_cohomologyLift_loc (hb : b.IsCart) (z : B.Het R n) :
    ∃ (U : S.EtChart) (_ : IsAffine U.left) (t : x.Lift U.hom)
      (y : (A.bch U.hom).Het R n),
      ((isCart_bc A U.hom).lift b t.span t.span_fac).pullHet R n y = z := by
  obtain ⟨i,y,h⟩ := EtCellContinuous.surj x.locTower x.locProj (fun _ _ => x.locProj_nat) (b := b) hb z
  refine ⟨x.locChart i, inferInstanceAs (IsAffine (x.locTower.obj i)), x.locLiftAt i, y, ?_⟩
  have aux (g : x.loc ⟶ x.locTower.obj i) (e : g = x.locTower.map le_top)
      (w : g ≫ x.locProj i = x.locMap) :
      ((isCart_bc A (x.locProj i)).lift b g w).pullHet R n y = z := by
    subst g
    exact h
  exact aux _ (x.span_locLiftAt i) (OverPoint.Lift.span_fac _)

private lemma exists_cohomologyEq_loc (hb : b.IsCart)
    {y z : A.Het R n} (e : b.pullHet R n y = b.pullHet R n z) :
    ∃ (U : S.EtChart) (_ : IsAffine U.left) (_ : x.Lift U.hom),
      (A.bc U.hom).pullHet R n y = (A.bc U.hom).pullHet R n z := by
  obtain ⟨i,h⟩ := EtCellContinuous.eq_bc x.locTower x.locProj (fun _ _ => x.locProj_nat) (b := b) hb e
  exact ⟨x.locChart i, inferInstanceAs (IsAffine (x.locTower.obj i)), x.locLiftAt i, h⟩

end LocalizationContinuity

/-- Restriction to fiber is bijective. -/
def FiberRestrictionBijective {S : Scheme.{0}} (A : Cell (SFT S)) (m : ℕ) (i : ℤ)
    (x : S.GeomPt) : Prop :=
  Function.Bijective ((A.bc x.hom).pullHet (ZMod m) i)

variable {S T : Scheme.{0}} {A : Cell (SFT S)} {B : Cell (SFT T)}
  {v : T ⟶ S} {f : Along B A v} {m : ℕ} {i : ℤ}

lemma fiberRestrictionBijective_iff (hf : f.IsCart) {x : S.GeomPt} (t : x.Lift v) :
    FiberRestrictionBijective B m i t.up ↔ Function.Bijective (hf.germHet (ZMod m) i t) := by
  induction x,t using OverPoint.Lift.induction with | taut y =>
  rw [← Function.Bijective.of_comp_iff' (hf.bijective_fiberHet (ZMod m) i y)]
  exact iff_of_eq (congrArg Function.Bijective
    (funext (hf.fiberHet_germHet (ZMod m) i y)).symm)

lemma fiberExactness_of_strictLocalization [EtCellContinuous.{0}] {x : S.GeomPt}
    (h : FiberRestrictionBijective (A.bch x.locMap) m i x.locPt) : FiberExactness A m i x := by
  let c := A.isCart_bc x.locMap
  have e := (fiberRestrictionBijective_iff c x.locLift).mp h
  constructor
  · intro a
    obtain ⟨b,rfl⟩ := e.surjective a
    obtain ⟨V,_,t,d,rfl⟩ := exists_cohomologyLift_loc c b
    refine ⟨V,t,d,Eq.symm ?_⟩
    exact (A.isCart_bc _).germHet_step (ZMod m) i c _ (by simp)
      x.locLift t t.locPt_span d
  · intro a ha
    have ha' : (A.bc x.locMap).pullHet (ZMod m) i a =
        (A.bc x.locMap).pullHet (ZMod m) i 0 := by
      apply e.injective
      rw [map_zero, map_zero, c.germHet_pullHet (ZMod m), ha]
    obtain ⟨V,_,t,h0⟩ := exists_cohomologyEq_loc c ha'
    rw [map_zero] at h0
    exact ⟨V,t,h0⟩

/-- The pointwise test controls restriction from any strict local over it:
all fiber classes lift, and classes coming from the tested level are
detected on the fiber. -/
lemma FiberExactness.control (hf : f.IsCart)
    (y : T.GeomPt) (hy : IsStrictCenter y.center)
    (h : FiberExactness A m i (y.push v)) :
    Function.Surjective ((B.bc y.hom).pullHet (ZMod m) i) ∧
      ∀ a, (B.bc y.hom).pullHet (ZMod m) i (f.pullHet (ZMod m) i a) = 0 →
        f.pullHet (ZMod m) i a = 0 := by
  constructor
  · intro b
    obtain ⟨a,rfl⟩ := (hf.bijective_fiberHet (ZMod m) i y).surjective b
    obtain ⟨V,t,c,rfl⟩ := h.lift a
    obtain ⟨r,e,w⟩ := hy.exists_lift _ v _ y.hom rfl t.fac
    let g := (A.isCart_bc _).lift f r e
    refine ⟨g.pullHet (ZMod m) i c, (hf.fiberHet_germHet (ZMod m) i y _).symm.trans ?_⟩
    exact congrArg _ ((A.isCart_bc _).germHet_step
      (ZMod m) i hf g (by simp [g]) _ t w c)
  · intro a ha
    rw [← hf.fiberHet_germHet (ZMod m), hf.germHet_pullHet (ZMod m)] at ha
    obtain ⟨V,t,h0⟩ := h.kill a
      ((hf.bijective_fiberHet (ZMod m) i y).injective (ha.trans (map_zero _).symm))
    obtain ⟨r,e,-⟩ := hy.exists_lift _ v _ y.hom rfl t.fac
    exact pullHet_eq_zero_of_cartesian (A.isCart_bc _) h0 _ e

/-- Pointwise exactness at each stage gives bijective restriction at the apex. -/
lemma fiberExactness_of_tower [EtCellContinuous.{0}]
    {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (P : Tower I) [P.Good] (u : ∀ j, P.obj j ⟶ S)
    (comm : ∀ ⦃j k⦄ (e : j ≤ k), P.map e ≫ u j = u k)
    {B : Cell (SFT (P.obj ⊤))} {v : P.obj ⊤ ⟶ S} (e : u ⊤ = v)
    {f : Along B A v} (hf : f.IsCart) (x : (P.obj ⊤).GeomPt) (hx : IsStrictCenter x.center)
    (h : ∀ (j : Stage I), FiberExactness (A.bch (u j)) m i (x.push (P.map le_top))) :
    FiberRestrictionBijective B m i x := by
  subst v
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    obtain ⟨j,a,rfl⟩ := EtCellContinuous.surj P u comm hf b
    exact ((h j).control
      ((A.isCart_bc _).isCart_lift hf _ (comm le_top)) x hx).2 a hb
  · obtain ⟨j⟩ := (inferInstance : Nonempty (Stage I))
    exact ((h j).control
      ((A.isCart_bc _).isCart_lift hf _ (comm le_top)) x hx).1

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
