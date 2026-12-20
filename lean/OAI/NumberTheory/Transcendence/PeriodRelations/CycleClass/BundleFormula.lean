module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Inputs for the splitting principle

To construct Chern characters uniformly for a number of cohomology theories and to transport
them through realization maps, we single out here the needed input, in terms of the `Coh` and
`C1` data types:

* functoriality on a class of good schemes
* vanishing in negative degree; decomposition on finite disjoint unions
* first Chern class of an invertible sheaf and its functoriality, additivity
* the projective bundle formula, for a bundle specified just via local charts
  (in particular for actual projectivizations)

See `Coh.BundleFormula` and `Coh.Splitting`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

section Geometry

variable {X P Y Q : Scheme.{0}}

/-- Projective bundle, with hyperplane line bundle. We require a chart over any sufficiently
small base (equivalently just members of some open cover). `n` is number of coordinates,
not dimension. -/
def FamilySpace (π : P ⟶ X) (n : ℕ) (L : P.Line) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    ∀ (T : Scheme.{0}) (i : T ⟶ X), Set.range i ⊆ U →
    ∃ t : T ⨯ PSpace (Fin n) ⟶ P, IsPullback t prod.fst π i ∧
      (t.lineMap L).Isomorphic (Scheme.Hom.lineMap prod.snd (PSpace.O1 (Fin n)))

lemma FamilySpace.pull {π : P ⟶ X} {n} {L} (h : FamilySpace π n L)
    {a : Q ⟶ P} {p : Q ⟶ Y} {b : Y ⟶ X} (sq : IsPullback a p π b) :
    FamilySpace p n (a.lineMap L) := by
  intro y
  obtain ⟨U, hy, hU⟩ := h (b y)
  refine ⟨b ⁻¹ᵁ U, hy, fun T i hi => ?_⟩
  obtain ⟨t, ht, hL⟩ := hU T (i ≫ b) (by rintro _ ⟨z, rfl⟩; exact hi ⟨z, rfl⟩)
  have w : t ≫ π = (prod.fst ≫ i) ≫ b := by rw [ht.w, Category.assoc]
  refine ⟨sq.lift _ _ w, .of_right ?_ (sq.lift_snd ..) sq, ?_⟩
  · rw [sq.lift_fst]
    exact ht
  · rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, sq.lift_fst]
    exact hL

lemma FamilySpace.fst (X : Scheme.{0}) (n : ℕ) :
    FamilySpace (prod.fst : X ⨯ PSpace (Fin n) ⟶ X) n
      (Scheme.Hom.lineMap prod.snd (PSpace.O1 (Fin n))) := by
  intro x
  refine ⟨⊤, trivial, fun T i _ =>
    ⟨_, (IsPullback.of_prod_fst_with_id i _).flip, ?_⟩⟩
  rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, prod.map_snd, Category.comp_id]

/-- A disjoint decomposition via open immersions. -/
structure Partition {ι : Type} {U : ι → Scheme.{0}} (f : ∀ i, U i ⟶ X) : Prop where
  isOpenImmersion (i : ι) : IsOpenImmersion (f i)
  partition (x : X) : ∃! i, x ∈ Set.range (f i)

end Geometry

universe u

variable {k R : Type} [CommRing k] [CommRing R]

namespace Coh

variable (H : Coh.{u} k R)

/-- Projective bundle formula map, for a would-be hyperplane class. -/
def pbfMap {X P : SchFT k} (π : P ⟶ X) (n : ℕ) (h : H.g P 2) (i : ℤ) :
    (∀ j : Fin n, H.g X (i - 2 * j.val)) →ₗ[R] H.g P i where
  toFun a := ∑ j : Fin n,
    H.cup P (show 2 * (j.val : ℤ) + (i - 2 * j.val) = i by omega)
      (H.pow P h j.val (by omega)) (H.pull π _ (a j))
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

lemma pbfMap_apply {X P : SchFT k} (π : P ⟶ X) (n : ℕ) (h : H.g P 2) (i : ℤ) (a) :
    H.pbfMap π n h i a =
      ∑ j : Fin n,
        H.cup P (show 2 * (j.val : ℤ) + (i - 2 * j.val) = i by omega)
          (H.pow P h j.val (by omega)) (H.pull π _ (a j)) :=
  rfl

/-- Bundle-formula input package. -/
structure BundleFormula (c : H.C1) (good : SchFT k → Prop) : Prop extends Law H good, C1Law H c good where
  neg {X} (hx : good X) {i} (hi : i < 0) : Subsingleton (H.g X i)
  partition {X} (hx : good X) {ι : Type} [Finite ι] {U : ι → SchFT k}
      (hu : ∀ i, good (U i)) (f : ∀ i, U i ⟶ X) (hf : Partition (fun i => (f i).hom)) (j : ℤ) :
    Function.Bijective (fun x => fun i => H.pull (f i) j x)
  pbf {X P} (hx : good X) (hp : good P) (π : P ⟶ X)
      {n : ℕ} {L} (h : FamilySpace π.hom n L) (i : ℤ) :
    Function.Bijective (H.pbfMap π n (c P L) i)

/-- The bundle formula on a class of quasi-projectives stable under smooth projective maps;
the hypotheses used for Chern characters. -/
structure Splitting (c : H.C1) (good : SchFT k → Prop) : Prop extends BundleFormula H c good where
  qp {X} (hx : good X) : IsQuasiProjective X.π
  stable {X : SchFT k} (hx : good X) {Y : SchFT k} (f : Y ⟶ X)
      [Smooth f.hom] [IsProjective f.hom] : good Y

variable {H} {c : H.C1} {good : SchFT k → Prop}

lemma BundleFormula.mono (hb : H.BundleFormula c good) {good' : SchFT k → Prop} (le : good' ≤ good) :
    H.BundleFormula c good' where
  pull_id hx := hb.pull_id (le _ hx)
  pull_comp hx hy hz := hb.pull_comp (le _ hx) (le _ hy) (le _ hz)
  pull_one hx hy := hb.pull_one (le _ hx) (le _ hy)
  pull_cup hx hy := hb.pull_cup (le _ hx) (le _ hy)
  iso hx := hb.iso (le _ hx)
  mul hx := hb.mul (le _ hx)
  pull hx hy := hb.pull (le _ hx) (le _ hy)
  neg hx := hb.neg (le _ hx)
  partition hx _ _ _ hu := hb.partition (le _ hx) (fun i => le _ (hu i))
  pbf hx hp := hb.pbf (le _ hx) (le _ hp)

lemma BundleFormula.pull_injective (hb : H.BundleFormula c good) {X P : SchFT k}
    (hx : good X) (hp : good P) (π : P ⟶ X)
    {n : ℕ} (hn : 0 < n) {L} (h : FamilySpace π.hom n L) (i : ℤ) :
    Function.Injective (H.pull π i) := by
  rw [injective_iff_map_eq_zero]
  intro x hx0
  let z : Fin n := ⟨0, hn⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j - 2 * z.val := ⟨i, by simp [z]⟩
  let a : ∀ b : Fin n, H.g X (j - 2 * b.val) := Pi.single z x
  have hj (b : Fin n) : H.pull π _ (a b) = 0 := by
    by_cases h : b = z
    · subst b; simpa only [a, Pi.single_eq_same]
    · simp [a, h]
  have : a = 0 := (hb.pbf hx hp π h j).injective (by
    rw [map_zero]
    simp [pbfMap_apply, hj])
  simpa only [a, Pi.single_eq_same, Pi.zero_apply] using congrFun this z

end Coh

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
