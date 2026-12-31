module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.BoxBasis
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Concert

/-!
# Finite fibers of the canvas
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands.Affinoid

namespace Cap
open Silk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {r : ℕ}


namespace Canvas
open MvPolynomial

variable {n : ℕ} (F : Canvas K r n)
  {A : Type} [CommRing A] [Algebra K A]

def rule (y : Vec r A) (i : Fin r) : MvPolynomial (Fin r) A :=
  X i ^ n - (1 + (∏ j, X j) * (C (y i) - map (algebraMap K A) (F.paint i)))

lemma rule_low (y : Vec r A) (i : Fin r) : ((F.rule y i) - X i ^ n).totalDegree < n := by
  cases subsingleton_or_nontrivial A
  · rw [Subsingleton.elim (_ - _) 0, totalDegree_zero]
    exact F.pos
  unfold rule
  rw [sub_right_comm, sub_self, zero_sub, totalDegree_neg]
  refine lt_of_le_of_lt (totalDegree_add ..) (max_lt ?_ ?_)
  · simpa using F.pos
  refine lt_of_le_of_lt (totalDegree_mul ..) ?_
  have h : (∏ j : Fin r, X (R := A) j).totalDegree ≤ r := by
    refine (totalDegree_finsetProd ..).trans ?_
    simp
  refine lt_of_le_of_lt (Nat.add_le_add h ((totalDegree_sub ..).trans (max_le ?_
    ((show _ ≤ (F.paint i).totalDegree by
      exact Finset.sup_mono (support_map_subset ..)).trans (F.crisp i).short)))) ?_
  · simp
  · have := F.size; omega

abbrev Fiber (y : Vec r A) := MvPolynomial (Fin r) A ⧸ Ideal.span (Set.range (F.rule y))

def basis (y : Vec r A) : Module.Basis (Fin r → Fin n) A (F.Fiber y) :=
  BoxBasis.basis _ _ F.pos (F.rule_low y)

/- abbrev instance danger: instance head Quotient ideal syntactic ideal F.rule y. -/
instance (y : Vec r A) : Module.Free A (F.Fiber y) := .of_basis (F.basis y)
instance (y : Vec r A) : Module.Finite A (F.Fiber y) := .of_basis (F.basis y)

lemma rank [Nontrivial A] (y : Vec r A) :
    Module.finrank A (F.Fiber y) = n ^ r := by
  rw [Module.finrank_eq_card_basis (F.basis y)]
  simp

def grain (y : Vec r A) (i : Fin r) : F.Fiber y :=
  Ideal.Quotient.mk _ (X i)

set_option backward.isDefEq.respectTransparency.types false in
lemma basis_eq (y : Vec r A) (e) :
    F.basis y e = ∏ i, F.grain y i ^ (e i).val := by
  unfold basis
  rw [BoxBasis.basis_apply, monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp [BoxBasis.exponent_apply, grain]

variable {B : Type} [CommRing B] [Algebra K B]

private lemma rule_iff [Algebra A B] [IsScalarTower K A B] (x : Vec r B) (y : Vec r A) :
    F.Shows x (algebraMap A B ∘ y) ↔ ∀ i, aeval x (F.rule y i) = 0 := by
  simp [rule, Shows, sub_eq_zero, aeval_map_algebraMap]

lemma grain_shows (y : Vec r A) : F.Shows (F.grain y) (algebraMap A _ ∘ y) := by
  rw [rule_iff]
  have : aeval (F.grain y) = Ideal.Quotient.mkₐ A _ := by ext; simp [grain]
  rw [this]
  exact fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))

set_option backward.isDefEq.respectTransparency.types false in
lemma grain_lift (f : A →ₐ[K] B) (y : Vec r A) (x : Vec r B)
    (h : F.Shows x (f ∘ y)) :
    ∃ g : F.Fiber y →ₐ[K] B, (∀ a, g (algebraMap A _ a) = f a) ∧ g ∘ F.grain y = x := by
  let := f.toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq' (by ext; exact (f.commutes _).symm)
  have z : Ideal.span (Set.range (F.rule y)) ≤ RingHom.ker (aeval x) :=
    Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (F.rule_iff x y).mp h i)
  let g : F.Fiber y →ₐ[A] B := Ideal.Quotient.liftₐ _ (aeval x) (fun a h => z h)
  refine ⟨g.restrictScalars K, fun a => g.commutes a, ?_⟩
  funext i
  simp [grain,g]

variable (A) in
lemma repr (y : Vec r A) (a : F.Fiber y) :
    ∃ p : MvPolynomial (Fin r) A, aeval (F.grain y) p = a := by
  have : aeval (F.grain y) = Ideal.Quotient.mkₐ A _ := by ext; simp [grain]
  rw [this]
  exact Ideal.Quotient.mkₐ_surjective _ _ a

/-- Characteristic polynomial of a function on the fiber. -/
def poem (y : Vec r A) (p : MvPolynomial (Fin r) K) : Polynomial A :=
  (Algebra.lmul A (F.Fiber y) (aeval (F.grain y) p)).charpoly

lemma poem_map (y : Vec r A) (p) (f : A →ₐ[K] B) :
    F.poem (f ∘ y) p = (F.poem y p).map f := by
  let z := f ∘ y
  let m := (IsScalarTower.toAlgHom K B (F.Fiber z)).comp f
  obtain ⟨g,hg,eg⟩ := F.grain_lift m y (F.grain z) (F.grain_shows z)
  have basis (e) : g (F.basis y e) = F.basis z e := by
    rw [basis_eq,basis_eq, ← eg]; simp
  have ev : g.comp (aeval (R := K) (F.grain y)) = aeval (F.grain z) := by
    rw [← eg]
    ext
    simp
  unfold poem
  rw [← show g _ = _ from AlgHom.congr_fun ev p]
  exact char_specialize (F.basis y) (F.basis z) _ g.toRingHom hg basis _

/-- All solutions with multiplicity. -/
structure Rhyme (y : Vec r A) (x : Fin (n^r) → Vec r A) : Prop where
  shows (i) : F.Shows (x i) y
  poem (p) : F.poem y p = ∏ i, (Polynomial.X - Polynomial.C (aeval (x i) p))

variable {F}
lemma show_map_iff (f : A →ₐ[K] B) (x y : Vec r A) (h : Function.Injective f) :
    F.Shows (f ∘ x) (f ∘ y) ↔ F.Shows x y := by
  refine ⟨fun g i => h ?_, fun g => g.map f⟩
  have : f.comp (aeval (R := K) x) = aeval (f ∘ x) := by ext; simp
  rw [map_pow,map_add,map_one,map_mul,map_prod,map_sub, ← AlgHom.comp_apply, this]
  exact g i

lemma rhyme_map (f : A →ₐ[K] B) (x : Fin (n^r) → Vec r A) (p : MvPolynomial (Fin r) K) :
    (∏ i, (Polynomial.X - Polynomial.C (aeval (f ∘ x i) p))) =
    (∏ i, (Polynomial.X - Polynomial.C (aeval (x i) p))).map f := by
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : f.comp (aeval (R := K) (x i)) = aeval (f ∘ x i) := by ext; simp
  rw [← this, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rfl

lemma Rhyme.map {y x} (h : F.Rhyme y x) (f : A →ₐ[K] B) :
    F.Rhyme (f ∘ y) (fun i => f ∘ x i) :=
  ⟨fun i => (h.shows i).map f, fun p => by rw [poem_map, h.poem, rhyme_map]⟩

lemma Rhyme.of_map {y x} (f : A →ₐ[K] B) (hf : Function.Injective f)
    (h : F.Rhyme (f ∘ y) (fun i => f ∘ x i)) : F.Rhyme y x := by
  refine ⟨fun i => (show_map_iff _ _ _ hf).mp (h.shows i), fun p => ?_⟩
  have e := h.poem p
  rw [poem_map,rhyme_map] at e
  exact Polynomial.map_injective f.toRingHom hf e

lemma Rhyme.perm {y : Vec r A} {x} (h : F.Rhyme y x) (e : Equiv.Perm (Fin (n^r))) :
    F.Rhyme y (x ∘ e) :=
  ⟨fun i => h.shows (e i), fun p => (h.poem p).trans
    (Equiv.prod_comp e (fun i => Polynomial.X - Polynomial.C (aeval (x i) p))).symm⟩

variable (F)
lemma root_hom (y : Vec r A) (x) (h : F.Shows x y) :
    ∃ g : F.Fiber y →ₐ[A] A, g ∘ F.grain y = x := by
  obtain ⟨g,hg,e⟩ := F.grain_lift (AlgHom.id K A) y x h
  exact ⟨{ g.toRingHom with commutes' := hg }, e⟩

lemma rhyme {L : Type} [Field L] [IsAlgClosed L] [Algebra K L] (y : Vec r L) :
    ∃ x, F.Rhyme y x ∧ ∀ w, F.Shows w y → ∃ i, x i = w := by
  obtain ⟨g,hg⟩ := concert ((Fintype.card_fin _).trans (F.rank y).symm)
  refine ⟨fun i => g i ∘ F.grain y, ⟨?_,?_⟩, ?_⟩
  · intro i
    have h := (F.grain_shows y).map ((g i).restrictScalars K)
    rw [show ((g i).restrictScalars K) ∘ (algebraMap L _ ∘ y) = y by ext; simp] at h
    exact h
  · intro p
    rw [poem,hg]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : aeval (g i ∘ F.grain y) =
        ((g i).restrictScalars K).comp (aeval (F.grain y)) := by ext; simp
    rw [this]
    rfl
  · intro w hw
    obtain ⟨u,rfl⟩ := F.root_hom y w hw
    obtain ⟨i,rfl⟩ := hg.surjective u
    exact ⟨i,rfl⟩

variable {F}
lemma Rhyme.concert {y : Vec r K} {x} (h : F.Rhyme y x) :
    ∃ g, Concert g ∧ ∀ i, g i ∘ F.grain y = x i := by
  choose g eg using fun i => F.root_hom y _ (h.shows i)
  refine ⟨g,fun a => ?_,eg⟩
  obtain ⟨p,rfl⟩ := F.repr _ y a
  change F.poem _ _ = _
  rw [h.poem]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : aeval (x i) = (g i).comp (aeval (F.grain y)) := by rw [← eg]; ext; simp
  rw [this]
  rfl

lemma Rhyme.unique {y : Vec r K} {x z} (h : F.Rhyme y x) (g : F.Rhyme y z) :
    ∃ e : Equiv.Perm (Fin (n^r)), z ∘ e = x := by
  obtain ⟨_,u,u'⟩ := h.concert
  obtain ⟨_,v,v'⟩ := g.concert
  obtain ⟨e,he⟩ := u.unique v
  exact ⟨e, funext fun i => by rw [Function.comp_apply, ← v', ← u', he]⟩

lemma Shows.integral [Algebra A B] [IsScalarTower K A B]
    (y : Vec r A) (x : Vec r B) (h : F.Shows x (algebraMap A B ∘ y)) (i) :
    IsIntegral A (x i) := by
  obtain ⟨g,hg,rfl⟩ := F.grain_lift (IsScalarTower.toAlgHom K A B) y x h
  let g' : F.Fiber y →ₐ[A] B := { g.toRingHom with commutes' := hg }
  exact (IsIntegral.of_finite A _).map g'

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Canvas
