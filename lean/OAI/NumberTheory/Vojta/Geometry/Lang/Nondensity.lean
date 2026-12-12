module

public import OAI.NumberTheory.Vojta.Geometry.Lang.Subvarieties
import OAI.NumberTheory.Vojta.Geometry.NoetherianInduction
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Vojta.Noetherian

/-!
# Reduction to nondensity

If the strengthened finiteness fails, some positive-dimensional
subvariety, necessarily of log general type, carries a Zariski dense
set of admissible points. In fact every nonempty open set contains
infinitely many of them.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

namespace OAI.NumberTheory.Vojta.Geometry.Lang

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- A support of a K-point. -/
noncomputable def val (x : Sp K ⟶ X) : X := x (IsLocalRing.closedPoint K)

/-- Counterexample, after reducing. -/
def Problem (K : Type) [Field K] : Prop :=
  ∃ (X : Scheme.{0}) (p : X ⟶ Sp K) (_ : IsProjective p)
    (_ : GeometricallyIntegral p) (_ : Nontrivial X)
    (D : Set X) (_ : IsClosed D) (_ : D ≠ Set.univ) (_ : GeomLogGeneral p D)
    (P : Set (Sp K ⟶ X)),
    Admissible p D P ∧
    (∀ x ∈ P, ∀ z, x z ∉ exceptional p D) ∧
    ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ → Set.Infinite {x ∈ P | val x ∉ Z}

lemma val_inj (p : X ⟶ Sp K)
    {x y : Sp K ⟶ X} (xp : x ≫ p = 𝟙 _) (yp : y ≫ p = 𝟙 _) (h : val x = val y) :
    x = y :=
  congrArg Scheme.pt.hom
    (Scheme.pt.rational_ext p (a := ⟨x⟩) (b := ⟨y⟩) (Scheme.pt.ext (xp.trans Sp.map_id.symm))
      (Scheme.pt.ext (yp.trans Sp.map_id.symm)) h)

private lemma dense_subvariety [NoetherianSpace X] {S : Set X} (hs : S.Infinite) :
    ∃ (W : Scheme.{0}) (k : W ⟶ X), IsIntegral W ∧ IsClosedImmersion k ∧
      ∀ C, IsClosed C → C ≠ Set.univ → Set.Infinite (k ⁻¹' S \ C) := by
  classical
  by_contra! hn
  obtain ⟨_, _, h, t, ht⟩ := globalize ∅ (fun x (t : Finset X) => x ∈ S → x ∈ t)
    (fun _ _ _ e h hx => Finset.mem_of_subset e (h hx)) (by
      intro W _ k _ _
      obtain ⟨C, hc, ne, fin⟩ := hn W k ‹_› ‹_›
      refine ⟨C, hc, ne, (fin.image k).toFinset, ?_⟩
      exact fun y hy hs => (Set.Finite.mem_toFinset _).mpr ⟨_, ⟨hs, hy⟩, rfl⟩)
  exact hs (t.finite_toSet.subset (fun x => ht x fun e => h e))

theorem reduce_to_nondensity
    (geom : ∀ {W : Scheme.{0}} [IsIntegral W] (q : W ⟶ Sp K) [IsProjective q],
      Dense {z : W | ∃ x : Sp K ⟶ W, x ≫ q = 𝟙 _ ∧ z ∈ Set.range x} →
      GeometricallyIntegral q)
    (step : ¬ Problem K) :
    Finiteness K := by
  intro X p _ D hD P hP good
  by_contra inf
  have := IsProjective.isProper p
  have := isNoetherian_of_finiteType p
  have val_inf : (val '' P).Infinite :=
    Set.Infinite.image (fun x hx y hy => val_inj p (hP.rational x hx) (hP.rational y hy)) inf
  obtain ⟨W, k, _, _, hw⟩ := dense_subvariety val_inf
  have := IsProjective.of_isClosedImmersion k
  let P' := {x | x ≫ k ∈ P}
  have hP' : Admissible (k ≫ p) (k ⁻¹' D) P' := hP.restrict k
  have good' (y) (hy : y ∈ P') (z) : y z ∉ exceptional (k ≫ p) (k ⁻¹' D) :=
    fun e => good _ hy z (exceptional_mono p D k e)
  have many (C : Set W) (hc : IsClosed C) (ne : C ≠ Set.univ) :
      Set.Infinite {y ∈ P' | val y ∉ C} := by
    intro f
    refine hw C hc ne ((f.image val).subset ?_)
    rintro w ⟨⟨x, hx, e⟩, hn⟩
    obtain ⟨y, rfl⟩ := IsClosedImmersion.exists_lift_of_reduced x k (by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
      exact ⟨_, e.symm⟩)
    have : val y = w := k.isClosedEmbedding.injective e
    subst w
    exact ⟨y, ⟨hx, hn⟩, rfl⟩
  have : Nontrivial W := by
    by_contra! h
    exact hw ∅ isClosed_empty Set.empty_ne_univ (Set.toFinite _)
  obtain ⟨x, hx, _⟩ := (many ∅ isClosed_empty (Set.empty_ne_univ)).nonempty
  have geom' : GeometricallyIntegral (k ≫ p) := by
    apply geom
    rw [dense_iff_closure_eq]
    by_contra ne
    obtain ⟨y, hy, hn⟩ := (many _ isClosed_closure ne).nonempty
    exact hn (subset_closure (show ∃ _, _ from ⟨y, hP'.rational y hy, _, rfl⟩))
  obtain ⟨nd, gt⟩ := general_of_notMem_exceptional _ _ (good' x hx (IsLocalRing.closedPoint _))
  exact step ⟨W, k ≫ p, inferInstance, geom', ‹_›, _, hD.preimage k.continuous, nd, gt,
    P', hP', good', many⟩

theorem number_field [NumberField K] (nf : NumberFieldFiniteness) : ¬ Problem K := by
  rintro ⟨X, p, _, _, _, D, hd, nd, gt, P, hP, good, many⟩
  exact many ∅ isClosed_empty Set.empty_ne_univ
    ((nf p hd nd gt hP good).subset (fun _ hx => hx.1))

end OAI.NumberTheory.Vojta.Geometry.Lang
