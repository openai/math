module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.HenselianAlgebras
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Basic
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.RootCharts
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids.Henselian
import OAI.RingTheory.HenselianPair.Lifting
import OAI.NumberTheory.Transcendence.Geo.Limit.Rings

/-!
# Henselization properties

Proof of HenFacts. We use
* The henselian pairs API for étale lifting and henselianness of integral extensions.
* That fixed-point equations x=p f(x) can be solved on a neighborhood, and
  that their solvability implies henselianness.
* Continuity over Spread towers for morphisms to finite-presentation targets.
-/

noncomputable section
open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Hen

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
variable {p : ℕ} {X Y Z : Scheme.{0}}

public theorem sp_bijective (f : A →+* B) :
    Function.Bijective ((Sp.map f).pt : (Sp B).pt R → _) ↔
    Function.Bijective (fun g : B →+* R => g.comp f) := by
  rw [← Function.Bijective.of_comp_iff' Sp.ptEquiv.bijective,
    ← Function.Bijective.of_comp_iff _ Sp.ptEquiv.bijective]
  refine iff_of_eq (congrArg Function.Bijective ?_)
  funext x
  change ((Sp.map f).pt x).toRingHom = _
  rw [Sp.map_pt, Sp.toRingHom_pt]
  rfl

public theorem rock_nis {D E : PolynomialModel R p} (f : D ⟶ E) :
    PolynomialModel.Nis f ↔ IsNeighborhood p (Sp.map f.rh) := by
  constructor
  · exact fun h => ⟨HasRingHomProperty.Spec_iff.mpr h.etale,
      fun _ _ h0 => (sp_bijective _).mpr (h.iso h0)⟩
  · exact fun h => ⟨HasRingHomProperty.Spec_iff.mp h.etale,
      fun {T} _ h0 => (sp_bijective _).mp (h.pt_bijective (by rw [h0]; exact IsNilpotent.zero))⟩

public abbrev Pair (p : ℕ) (R : Type) [CommRing R] :=
  HenselianRing R (Ideal.span {(p : R)})

lemma pt_sp_nhd [hR : Pair p R] (f : Sp B ⟶ Sp A) (h : IsNeighborhood p f) :
    Function.Bijective (f.pt : (Sp B).pt R → _) := by
  let g := Sp.pre f
  rw [←Sp.map_pre f] at h ⊢
  have t : g.Etale := HasRingHomProperty.Spec_iff.mp h.etale
  algebraize [g]
  let k : PolynomialModel.ofSmooth A p B ⟶ PolynomialModel.ofSmooth A p A := PolynomialModel.hom (Algebra.ofId A B)
  rw [sp_bijective, Function.bijective_iff_existsUnique]
  exact Affinoids.Tube.nis_lift ((rock_nis k).mpr h) R hR

public lemma pt_nhd [IsAffine X] [IsAffine Y] [Pair p R]
    {f : X ⟶ Y} (h : IsNeighborhood p f) :
    Function.Bijective (f.pt : X.pt R → _) :=
  (Function.Bijective.of_comp_iff' Y.isoSpec.hom.pt_bijective _).mp
    ((Function.Bijective.of_comp_iff _ X.isoSpec.inv.pt_bijective).mp
      (pt_sp_nhd (X.isoSpec.inv ≫ f ≫ Y.isoSpec.hom)
        ((IsNeighborhood.of_isIso _ _).comp (h.comp (.of_isIso ..)))))

public theorem universal (p : ℕ) (X : Scheme.{0}) [IsAffine X] [Pair p R] :
    Function.Bijective ((π p X).pt : (Hen p X).pt R → _) := by
  rw [Function.bijective_iff_existsUnique]
  exact fun x => (pt_uniq x _).mpr (unique p X _ _ (fun _ _ _ h =>
    (pt_uniq x _).mp ((Function.bijective_iff_existsUnique _).mp (pt_nhd h) x)))

public theorem universal_sp (p : ℕ) [IsAffine X] [Pair p R]
    (f : Sp R ⟶ X) : ∃! g, g ≫ π p X = f :=
  (pt_uniq ⟨f⟩ _).mp ((Function.bijective_iff_existsUnique _).mp (universal ..) _)

lemma universal_pair (p : ℕ) [IsAffine X] [IsAffine Y] [Pair p Γ(Y, ⊤)]
    (f : Y ⟶ X) : ∃! g, g ≫ π p X = f := by
  obtain ⟨g, e, u⟩ := universal_sp p (Y.isoSpec.inv ≫ f)
  refine ⟨Y.isoSpec.hom ≫ g, by simp [e], fun a h => ?_⟩
  rw [←u (Y.isoSpec.inv ≫ a) ((Category.assoc ..).trans (congrArg (_ ≫ ·) h))]
  simp

section
open Spread Polynomial Filter

lemma descend {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (R : RingTower I) [R.Good] (q : Polynomial (R.obj ⊤)) :
    ∃ i ≠ ⊤, ∃ r : Polynomial (R.obj i), r.map (R.map le_top).hom = q := by
  have e : ∀ᶠ i in stages I, ∀ n ∈ q.support, ∃ a : R.obj i,
      (R.map le_top).hom a = q.coeff n :=
    (eventually_all_finset _).mpr (fun _ _ => R.eventually_lift _)
  obtain ⟨i, hi, h⟩ := e.exists_stage
  refine ⟨i, hi, ?_⟩
  change q ∈ Polynomial.lifts _
  rw [lifts_iff_coeff_lifts]
  intro n
  by_cases ht : q.coeff n = 0
  · rw [ht]
    exact ⟨_, map_zero _⟩
  · exact h n (mem_support_iff.mpr ht)

lemma factors (T : System p X) {i : T.I} (hi : i ≠ ⊤)
    (f : T.tower.gamma.obj i →+* B) (h : IsNeighborhood p (Sp.map f)) :
    ∃ g, RingHom.comp g f = (T.tower.gamma.map le_top).hom := by
  let Y := T.tower.obj ⊤
  let Z := T.tower.obj i
  obtain ⟨u, e⟩ := (T.unique_over hi Z.toSpecΓ h).exists
  refine ⟨Sp.pre (Y.isoSpec.inv ≫ u), ?_⟩
  apply Function.LeftInverse.injective Sp.pre_map
  rw [Sp.map_comp, Sp.map_pre, Category.assoc, e, Scheme.toSpecΓ_naturality]
  exact Y.isoSpec.inv_hom_id_assoc _

lemma tip (T : System p X) : Pair p (T.tower.gamma.obj ⊤) := by
  apply Affinoids.Space.Hen.of_solve
  intro q
  obtain ⟨i, hi, r, rfl⟩ := descend _ q
  let R := T.tower.gamma.obj i
  obtain ⟨E, f, h, a, e⟩ := PolynomialModel.nis_contract (PolynomialModel.ofSmooth R p R) r
  obtain ⟨g, eg⟩ := factors T hi f.rh ((rock_nis f).mp h)
  refine ⟨g a, ?_⟩
  rw [← eg, ←Polynomial.map_map, eval_map_apply]
  simpa only [map_mul, map_natCast] using congrArg g e

public theorem pair_hen (p : ℕ) (X : Scheme.{0}) [IsAffine X] :
    Pair p Γ(Hen p X, ⊤) := tip (system p X)

end

public lemma pair_integral (p : ℕ) [IsAffine X] [Pair p Γ(X, ⊤)]
    (f : Y ⟶ X) [IsIntegralHom f] : Pair p Γ(Y, ⊤) := by
  have h := RingTheory.HenselianPair.integral (Ideal.span {(p:Γ(X, ⊤))}) f.appTop.hom
    (f.isIntegral_app _ (isAffineOpen_top X))
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
  exact h

public lemma integral (p : ℕ) [IsAffine X] [IsAffine Y] (f : Y ⟶ X) [IsIntegralHom f] :
    IsPullback (map p f) (π p Y) (π p X) f := by
  have := pair_hen p X
  have := pair_integral p (pullback.fst (π p X) f)
  have := isAffine_of_isAffineHom (pullback.fst (π p X) f)
  obtain ⟨u, eu⟩ := (universal_pair p (pullback.snd (π p X) f)).exists
  have em : u ≫ map p f = pullback.fst _ _ := by
    apply (universal_pair p (pullback.fst (π p X) f ≫ π p X)).unique _ rfl
    rw [Category.assoc, naturality, ←Category.assoc, eu, pullback.condition]
  obtain ⟨v, hv₁, hv₂⟩ := (IsPullback.of_hasPullback ..).exists_lift _ _ (naturality p f)
  have uv : u ≫ v = 𝟙 _ := by ext1 <;> simp [hv₁, hv₂, eu, em]
  have vu : v ≫ u = 𝟙 _ := by
    rw [← map_id]
    exact eq p _ (by simp [eu, hv₂])
  exact .of_iso_pullback ⟨naturality p f⟩ ⟨v, u, vu, uv⟩ hv₁ hv₂

open Spread

public lemma extend [IsAffine X] [IsAffine Z] (f : Y ⟶ X) [IsIntegralHom f]
    {g : Z ⟶ Y} (hg : IsNeighborhood p g) :
    ∃ (W : Scheme.{0}) (j : W ⟶ X), IsAffine W ∧ IsNeighborhood p j ∧
      ∃ s, s ≫ g = pullback.fst f j := by
  have := isAffine_of_isAffineHom f
  obtain ⟨u, eu⟩ := (uniq_over (𝟙 Y) hg).exists
  rw [Category.comp_id] at eu
  let T := system p X
  have h : T.tower.Natural (Tower.const _ X) T.proj := by
    intro i j hij
    rw [T.compat]
    simp
  have c := Tower.cartesian_const (I := T.I) f
  let P := Tower.pb c.natural h
  have : P.Good := (c.pb_snd h).good_of_qcqs (fun _ => inferInstance) (fun _ => inferInstance)
  let π (i) : P.obj i ⟶ Y := pullback.fst f (T.proj i)
  have e {i j} (hij : i ≤ j) : P.map hij ≫ π i = π j :=
    (Tower.natural_pb_fst c.natural h hij).trans (Category.comp_id _)
  obtain ⟨v, ev, -⟩ := (integral p f).flip.exists_lift (π ⊤) _ (pullback.condition ..)
  obtain ⟨i, hi⟩ := exists_stage T.I
  have := hg.etale
  obtain ⟨k, hk, hik, a, -, ha⟩ := (P.descends_map hi g (π i) (v ≫ u)
    (by rw [Category.assoc, eu, ev, e])).exists_stage
  exact ⟨_, T.proj k, inferInstance, T.nhd hk, a, ha.trans (e hik)⟩

public theorem assemblyStep_henFacts : HenFacts where
  henselian := pair_hen
  pt _ _ _ _ _ _ := universal _ _
  integral p _ _ _ _ f _ := integral p f
  extend := extend

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Hen
