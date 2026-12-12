module

import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageGauss
public import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
public import Mathlib.AlgebraicGeometry.FunctionField
public import OAI.NumberTheory.Transcendence.Geo.Proj.Segre
public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector

/-!
# Proper + locally factorial + rational-function-valued separators = projective

A natural procedure emitting a value in R(t) at any local-ring-valued
point can be captured by a morphism to projective space.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.Coverage

variable {X Y : Scheme.{0}}

/-- Specialization compatibility. -/
lemma os_of_specializes {x y : X} (h : x ⤳ y) :
    ∃ φ, (X.ptOs y).map φ = X.ptOs x :=
  ⟨(X.presheaf.stalkSpecializes h).hom, Scheme.pt.ext
    (Scheme.SpecMap_stalkSpecializes_fromSpecStalk h)⟩

section

variable [IsIntegral X]

/-- Short wrapper for the function field. -/
def FF (X : Scheme.{0}) [IsIntegral X] : Type := X.functionField

instance : Field (FF X) := inferInstanceAs (Field X.functionField)

def gpt (X : Scheme.{0}) [IsIntegral X] : X.pt (FF X) := X.ptOs (genericPoint X)

instance (x : X) : Algebra (X.Os x) (FF X) :=
  inferInstanceAs (Algebra (X.presheaf.stalk x) X.functionField)
instance (x : X) : IsFractionRing (X.Os x) (FF X) :=
  inferInstanceAs (IsFractionRing (X.presheaf.stalk x) X.functionField)

lemma eq_gpt (x : X) :
    (X.ptOs x).map (algebraMap _ (FF X)) = gpt X :=
  Scheme.pt.ext (Scheme.SpecMap_stalkSpecializes_fromSpecStalk
    (genericPoint_specializes x))

lemma osDomain (x : X) : IsDomain (X.Os x) :=
  Function.Injective.isDomain _ (IsFractionRing.injective (X.Os x) (FF X))

/-- Extend compatible data. -/
lemma extend_generic [IsSeparated (terminal.from Y)] [LocallyOfFiniteType (terminal.from Y)]
    (g : Y.pt (FF X)) (f : ∀ x : X, Y.pt (X.Os x))
    (hf : ∀ x, (f x).map (algebraMap _ (FF X)) = g) :
    ∃ p : X ⟶ Y, ∀ {R : Type} [CommRing R] [IsLocalRing R] (z : X.pt R),
      p.pt z = (f z.support).map z.evalOs := by
  refine Scheme.exists_hom_of_localPt _ ?_ (terminal.from X) (terminal.from Y)
    (fun _ => Scheme.pt.ext (Subsingleton.elim ..))
  intro R S _ _ _ _ z i
  have s : (z.map i).support ⤳ z.support :=
    z.specializes_support ((Sp.map i) (IsLocalRing.closedPoint S))
  obtain ⟨t, ht⟩ := os_of_specializes s
  have e : (algebraMap _ (FF X)).comp t = algebraMap _ _ := by
    apply Scheme.ptOs_map_injective
    rw [← Scheme.pt.map_map, ht, eq_gpt, eq_gpt]
  have v : f (z.map i).support = (f z.support).map t := by
    let x := (z.map i).support
    have : IsSchemeTheoreticallyDominant (Sp.map (algebraMap (X.Os x) (FF X))) :=
      dense_specMap (CommRingCat.ofHom (algebraMap (X.Os x) (FF X)))
         (IsFractionRing.injective (X.Os x) (FF X))
    apply Scheme.pt.ext
    refine ext_of_dense (terminal.from Y) (Subsingleton.elim ..)
      (Sp.map (algebraMap (X.Os x) (FF X))) ?_
    have h : (f x).map (algebraMap _ (FF X)) =
        ((f z.support).map t).map (algebraMap _ _) := by rw [Scheme.pt.map_map, e, hf, hf]
    exact congrArg Scheme.pt.hom h
  have e' : (z.map i).evalOs.comp t = i.comp z.evalOs := by
    apply Scheme.ptOs_map_injective
    rw [← Scheme.pt.map_map, ht, ← Scheme.pt.map_map,
      Scheme.pt.ptOs_map_evalOs, Scheme.pt.ptOs_map_evalOs]
  rw [v, Scheme.pt.map_map, e', Scheme.pt.map_map]

end

structure Separator (σ : Type) (X : Scheme.{0}) where
  val {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R) : Gauss σ R
  natural {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    (x : X.pt R) (f : R →+* S) : val (x.map f) = Gauss.map σ f (val x)

open MvPolynomial PSpace
variable {σ R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

/-- A bounded presentation with a projective coordinate point. -/
def Records {d : Finset (σ →₀ ℕ)} (x : Gauss σ R)
    (P : (PSpace (Bool × d)).pt R) (a b : MvPolynomial σ R) : Prop :=
  Gauss.Presents x a b ∧ a.support ⊆ d ∧ b.support ⊆ d ∧
    Rep P (fun i => if i.1 then coeff i.2.val a else coeff i.2.val b)

variable {d : Finset (σ →₀ ℕ)} {x y : Gauss σ R}
    {a b a' b' : MvPolynomial σ R} {P Q : (PSpace (Bool × d)).pt R}

lemma Records.exists_pt (h : Gauss.Presents x a b)
    (ha : a.support ⊆ d) (hb : b.support ⊆ d) :
    ∃ P : (PSpace (Bool × d)).pt R, Records x P a b := by
  obtain ⟨i, hi⟩ := (Gauss.unit_poly b).mp h.unit
  refine ⟨_, h, ha, hb, rep_ofVec _ (unimod_of_isUnit
    (i := (false, ⟨i, hb (mem_support_iff.mpr hi.ne_zero)⟩)) hi)⟩

lemma Records.map (h : Records x P a b) (f : R →+* S) :
    Records (Gauss.map σ f x) (P.map f) (MvPolynomial.map f a) (MvPolynomial.map f b) := by
  refine ⟨h.1.map f, (support_map_subset ..).trans h.2.1,
    (support_map_subset ..).trans h.2.2.1, ?_⟩
  convert h.2.2.2.map f using 1
  funext i
  simp [coeff_map, apply_ite f]

lemma Records.eq_iff (h : Records x P a b) (h' : Records y Q a' b') :
    P = Q ↔ ∃ u : Rˣ, C (u:R) * a = a' ∧ C (u:R) * b = b' := by
  rw [h.2.2.2.eq_iff h'.2.2.2]
  refine exists_congr fun u => ⟨fun e => ?_, fun ⟨ha, hb⟩ => ?_⟩
  · constructor
    · ext i
      by_cases hi : i ∈ d
      · rw [coeff_C_mul]
        exact congrFun e (true, ⟨i, hi⟩)
      · rw [coeff_C_mul, notMem_support_iff.mp (mt (@h.2.1 i) hi),
          notMem_support_iff.mp (mt (@h'.2.1 i) hi), mul_zero]
    · ext i
      by_cases hi : i ∈ d
      · rw [coeff_C_mul]
        exact congrFun e (false, ⟨i, hi⟩)
      · rw [coeff_C_mul, notMem_support_iff.mp (mt (@h.2.2.1 i) hi),
          notMem_support_iff.mp (mt (@h'.2.2.1 i) hi), mul_zero]
  · subst a' b'
    funext i
    simp [Units.smul_def]

lemma Records.unique (h : Records x P a b) (h' : Records y P a' b') : x = y := by
  obtain ⟨u, rfl, rfl⟩ := (h.eq_iff h').mp rfl
  apply h'.1.unit.mul_left_inj.mp
  rw [← h'.1.eqn, map_mul, map_mul, h.1.eqn, mul_left_comm]

/-- Given a bounded presentation of the generic fraction over a
fraction field, lift the point to the local ring with the same bounds. -/
lemma lift_records [IsDomain S] [Algebra S R] [IsFractionRing S R]
    [UniqueFactorizationMonoid S]
    [IsDomain R] (h : Records x P a b) (r : Gauss.ReducedPair a b)
    (z : Gauss σ S) (e : Gauss.map σ (algebraMap S R) z = x) :
    ∃ Q : (PSpace (Bool × d)).pt S,
      Q.map (algebraMap S R) = P ∧ ∃ c d, Records z Q c d := by
  obtain ⟨c, p, hcp, rcp⟩ := Gauss.exists_reduced z
  subst x
  obtain ⟨u, ea, eb⟩ := Gauss.reduced_unique h.1 r (hcp.map _) (Gauss.reduced_map_fraction rcp)
  have sc : c.support ⊆ d := by
    rw [← support_map_of_injective c (IsFractionRing.injective S R), ← ea]
    intro i hi
    rw [mem_support_iff, coeff_C_mul] at hi
    exact h.2.1 (mem_support_iff.mpr (right_ne_zero_of_mul hi))
  have sp : p.support ⊆ d := by
    rw [← support_map_of_injective p (IsFractionRing.injective S R), ← eb]
    intro i hi
    rw [mem_support_iff, coeff_C_mul] at hi
    exact h.2.2.1 (mem_support_iff.mpr (right_ne_zero_of_mul hi))
  obtain ⟨Q, hQ⟩ := Records.exists_pt hcp sc sp
  exact ⟨Q, ((h.eq_iff (hQ.map _)).mpr ⟨u, ea, eb⟩).symm, c, p, hQ⟩

variable [IsIntegral X]

/-- Capture one separator. -/
lemma Separator.capture (t : Separator σ X)
    (h : ∀ x : X, UniqueFactorizationMonoid (X.Os x)) :
    ∃ (ι : Type) (_ : Finite ι) (p : X ⟶ PSpace ι),
      ∀ {R : Type} [CommRing R] [IsLocalRing R] (x y : X.pt R),
        p.pt x = p.pt y → t.val x = t.val y := by
  classical
  obtain ⟨a, b, hab, hr⟩ := Gauss.exists_reduced (t.val (gpt X))
  let d := a.support ∪ b.support
  obtain ⟨P, hP⟩ := Records.exists_pt (d := d) hab
    Finset.subset_union_left Finset.subset_union_right
  let : ∀ x : X, IsDomain (X.Os x) := osDomain
  choose Q e hQ using fun x : X => lift_records hP hr (t.val (X.ptOs x))
    (by rw [← t.natural, eq_gpt])
  obtain ⟨p, hp⟩ := extend_generic P Q e
  refine ⟨_, inferInstance, p, ?_⟩
  intro R _ _ x y he
  have recd (z : X.pt R) : ∃ a b, Records (t.val z) (p.pt z) a b := by
    obtain ⟨_, _, v⟩ := hQ z.support
    have := v.map z.evalOs
    rw [← hp, ← t.natural, z.ptOs_map_evalOs] at this
    exact ⟨_, _, this⟩
  obtain ⟨_, _, vx⟩ := recd x
  obtain ⟨_, _, vy⟩ := recd y
  rw [he] at vx
  exact vx.unique vy

lemma capture_many {I : Type} (t : I → Separator σ X)
    (h : ∀ x : X, UniqueFactorizationMonoid (X.Os x)) (s : Finset I) :
    ∃ (ι : Type) (_ : Finite ι) (p : X ⟶ PSpace ι),
      ∀ {R : Type} [CommRing R] [IsLocalRing R] (x y : X.pt R),
      p.pt x = p.pt y → ∀ j ∈ s, (t j).val x = (t j).val y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let z : Separator σ X := ⟨fun _ => 0, by intros; simp⟩
    obtain ⟨ι, hι, p, _⟩ := z.capture h
    exact ⟨ι, hι, p, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨ι, hι, p, hp⟩ := ih
    obtain ⟨κ, hκ, q, hq⟩ := (t i).capture h
    refine ⟨_, inferInstance, prod.lift p q ≫ segre ι κ, ?_⟩
    intro R _ _ x y e j hj
    have := segre_mono ι κ
    have ee : x.hom ≫ prod.lift p q = y.hom ≫ prod.lift p q := by
      rw [← cancel_mono (segre ι κ), Category.assoc, Category.assoc]
      exact congrArg Scheme.pt.hom e
    rcases Finset.mem_insert.mp hj with rfl | hx
    · exact hq x y (Scheme.pt.ext (by
        change x.hom ≫ q = y.hom ≫ q
        simpa only [Category.assoc, prod.lift_snd] using congrArg (· ≫ prod.snd) ee))
    · exact hp x y (Scheme.pt.ext (by
        change x.hom ≫ p = y.hom ≫ p
        simpa only [Category.assoc, prod.lift_fst] using congrArg (· ≫ prod.fst) ee)) j hx

/-- If finitely many separators separate (on local points over base),
a proper locally factorial integral scheme is projective. -/
lemma projective_of_separates (f : X ⟶ Y) [IsProper f] {I : Type} [Finite I]
    (t : I → Separator σ X)
    (sep : ∀ {R : Type} [CommRing R] [IsLocalRing R] (x y : X.pt R), f.pt x = f.pt y →
      (∀ i, (t i).val x = (t i).val y) → x = y)
    (h : ∀ x : X, UniqueFactorizationMonoid (X.Os x)) :
    IsProjective f := by
  cases nonempty_fintype I
  obtain ⟨ι, hι, p, hp⟩ := capture_many t h Finset.univ
  refine ⟨ι, hι, p, ?_⟩
  rw [IsClosedImmersion.iff_isProper_and_mono]
  refine ⟨(IsProper.comp_iff (g := prod.fst)).mp (by rw [prod.lift_fst]; infer_instance),
    Scheme.Hom.mono_of_localPt _ ?_⟩
  intro R _ _ x y e
  refine sep x y ?_ (fun i => hp x y ?_ i (Finset.mem_univ _))
  · rw [← prod.lift_fst f p, Scheme.pt.pt_comp, Scheme.pt.pt_comp, e]
  · rw [← prod.lift_snd f p, Scheme.pt.pt_comp, Scheme.pt.pt_comp, e]

end OAI.NumberTheory.Transcendence.AGp.Coverage
