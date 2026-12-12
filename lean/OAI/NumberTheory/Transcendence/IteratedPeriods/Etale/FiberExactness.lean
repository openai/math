module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.FiberGerms
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Pointwise exactness of étale cohomology

Classes on the geometric fiber lift to étale neighborhoods, and classes
restricting to zero vanish on a neighborhood. Universal pointwise exactness
identifies the presheaf stalk with the cohomology of the geometric fiber.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open AlgebraicGeometry CategoryTheory Cell

attribute [local irreducible] Along.pullHet Et.pull Et.post CxSh.sectionCx CxSh.god

variable {S T U : Scheme.{0}} {A : Cell (SFT S)} {B : Cell (SFT T)}
  {C : Cell (SFT U)} {v : T ⟶ S} {u : U ⟶ T}

/-- Lifting and vanishing of cohomology classes on étale neighborhoods. -/
structure FiberExactness (A : Cell (SFT S)) (m : ℕ) (i : ℤ) (x : S.GeomPt) : Prop where
  lift (a : A.relHet (ZMod m) i x) :
    ∃ (V : S.EtChart) (t : x.Lift V.hom) (b : (A.bch V.hom).Het (ZMod m) i),
      chartHet V b x t = a
  kill (b : A.Het (ZMod m) i) (e : (A.bc x.hom).pullHet (ZMod m) i b = 0) :
    ∃ (V : S.EtChart) (_ : x.Lift V.hom),
      (A.bc V.hom).pullHet (ZMod m) i b = 0

variable {R : Type} [Ring R] {m : ℕ} {i : ℤ}

lemma pullHet_lift_apply {g : Along B A v} (hg : g.IsCart)
    {w : U ⟶ S} (f : Along C A w) (e : u ≫ v = w) (a : A.Het R i) :
    (hg.lift f u e).pullHet R i (g.pullHet R i a) =
      f.pullHet R i a := by
  rw [← LinearMap.comp_apply, ← Along.pullHet_comp' _ _ _ _ e, Along.IsCart.lift_comp']

lemma pullHet_eq_zero_of_cartesian {g : Along B A v} (hg : g.IsCart)
    {a : A.Het R i} (ha : g.pullHet R i a = 0)
    {w : U ⟶ S} (f : Along C A w) (e : u ≫ v = w) :
    f.pullHet R i a = 0 := by
  rw [← pullHet_lift_apply hg f e, ha, map_zero]

lemma FiberExactness.bijective (x : S.GeomPt) (hx : FiberExactness A m i x)
    (h : ∀ (V : S.EtChart) (t : x.Lift V.hom), FiberExactness (A.bch V.hom) m i t.up) :
    Function.Bijective (preHetFiber (A := A) (R := ZMod m) (i := i) (x := x)) := by
  have he : MorphismProperty.IsMultiplicative @Etale.{0} :=
    HasRingHomProperty.isMultiplicative RingHom.Etale.stableUnderComposition
      RingHom.Etale.containsIdentities
  have : MorphismProperty.IsStableUnderComposition @Etale.{0} :=
    he.toIsStableUnderComposition
  constructor
  · intro a b e
    obtain ⟨V,t,c,d,rfl,rfl⟩ := (EtSite S).germ_surj₂ _ _ a b
    let g := (A.isCart_bc V.hom).lift (A.bc _) t.hom t.fac
    have hg := (A.isCart_bc V.hom).isCart_lift (A.isCart_bc _) _ t.fac
    change (A.bch V.hom).Het (ZMod m) i at c d
    have e' : g.pullHet (ZMod m) i (c - d) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact e
    obtain ⟨W,r,he⟩ := (h V t).kill _ (pullHet_eq_zero_of_cartesian hg e' _ (Category.id_comp _))
    -- As in Associate.preHet_germ_eq
    let l : x.Lift (V.join W).hom := ⟨r.hom, by
      change r.hom ≫ W.hom ≫ V.hom = _
      rw [← Category.assoc, r.fac]; exact t.fac⟩
    refine ((EtSite S).germ_eq ..).mpr ⟨V.join W,l,V.joinHom W,OverPoint.Lift.ext r.fac,?_⟩
    have eq := pullHet_eq_zero_of_cartesian ((A.bch V.hom).isCart_bc _) he
      (A.chartArrow (V.joinHom W)) (Category.id_comp W.hom)
    rw [map_sub, sub_eq_zero] at eq
    exact eq
  · intro a
    obtain ⟨V,t,b,rfl⟩ := hx.lift a
    exact ⟨_, preHetFiber_germ V t b⟩

theorem FiberExactness.fiberGerms (h : ∀ {T : Scheme.{0}} {v : T ⟶ S} {B : Cell (SFT T)}
    {f : Along B A v}, f.IsCart → ∀ (m : ℕ) [NeZero m] (i : ℤ) (x : T.GeomPt),
      FiberExactness B m i x) :
    FiberGerms A :=
  ⟨fun {_} {B} _ _ hf m _ i x =>
    FiberExactness.bijective x (h hf m i x)
      (fun V t => h ((B.isCart_bc V.hom).comp hf) m i t.up)⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
