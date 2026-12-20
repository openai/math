module

public import OAI.NumberTheory.Transcendence.TateAlgebra.FiniteTests

/-!
# The two settings

Affinoid algebras of rigid or dagger flavor. Common basic facts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TateAlgebra

open Filter Topology

inductive Flavor
| rigid
| dagger

namespace Flavor

variable (s : Flavor) (ι : Type) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]

def Ball : Type :=
  match s with
  | .rigid => T ι K 1
  | .dagger => W ι K

instance : NormedCommRing (s.Ball ι K) := by cases s <;> unfold Ball <;> infer_instance

instance : NormedAlgebra K (s.Ball ι K) := by
  cases s
  · exact inferInstanceAs (NormedAlgebra K (T ι K 1))
  · exact inferInstanceAs (NormedAlgebra K (W ι K))

variable {ι K}

def X : ι → s.Ball ι K := by
  cases s
  · exact T.X
  · exact W.X

def incl : s.Ball ι K →ₐ[K] T ι K 1 := by
  cases s
  · exact .id _ (T ι K 1)
  · exact W.incl

@[simp] lemma norm_incl (f : s.Ball ι K) : ‖s.incl f‖ = ‖f‖ := by cases s <;> rfl
@[simp] lemma incl_X (i) : s.incl (s.X i : s.Ball ι K) = T.X i := by cases s <;> rfl

lemma isometry : Isometry (s.incl : s.Ball ι K → _) :=
  AddMonoidHomClass.isometry_of_norm s.incl s.norm_incl

@[simp] lemma norm_X (i) : ‖(s.X i : s.Ball ι K)‖ = 1 := by
  rw [← s.norm_incl, incl_X, T.norm_X]
  rfl

def poly : MvPolynomial ι K →ₐ[K] s.Ball ι K :=
  MvPolynomial.aeval s.X

@[simp] lemma poly_X (i : ι) : s.poly (MvPolynomial.X i) = (s.X i : s.Ball ι K) :=
  MvPolynomial.aeval_X ..

variable [CompleteSpace K]

lemma poly_dense₀ : DenseRange ((s.incl.comp s.poly) : MvPolynomial ι K → _) := by
  let p := s.incl.comp (s.poly (ι := ι) (K := K))
  intro f
  change f ∈ p.range.topologicalClosure
  induction f using T.induction with
  | closed => exact p.range.isClosed_topologicalClosure
  | add _ _ h h' => exact add_mem h h'
  | monomial a d =>
    apply p.range.le_topologicalClosure
    exact ⟨a • mon MvPolynomial.X d, by simp [map_mon,p]⟩

lemma incl_dense : DenseRange (s.incl : s.Ball ι K → _) :=
  s.poly_dense₀.mono (by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩)

lemma poly_dense : DenseRange (s.poly : MvPolynomial ι K → _) :=
  Metric.denseRange_iff.mpr fun f ε h => by
    obtain ⟨g,hg⟩ := s.poly_dense₀.exists_dist_lt (s.incl f) h
    rw [AlgHom.comp_apply, s.isometry.dist_eq] at hg
    exact ⟨g,hg⟩

variable [Finite ι]

instance : IsNoetherianRing (s.Ball ι K) := by
  cases s
  · exact inferInstanceAs (IsNoetherianRing (T ι K 1))
  · exact inferInstanceAs (IsNoetherianRing (W ι K))

lemma testsContinuous : TestsContinuous.{0} K (s.Ball ι K) := by
  cases s
  · exact T.testsContinuous (ι := ι) (K := K)
  · exact W.testsContinuous (ι := ι) (K := K)

lemma finite_field {A : Type} [CommRing A] [Algebra K A] (h : IsField A) :
    ∀ p : s.Ball ι K →ₐ[K] A, Function.Surjective p → FiniteDimensional K A := by
  cases s
  · exact T.finite_field' (ι := ι) h
  · exact W.finite_field' (ι := ι) h

end Flavor

open Flavor

/-- Quotient of a Tate or Washnitzer algebra. -/
def Aff (s : Flavor) (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CommRing A] [Algebra K A] : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (p : s.Ball ι K →ₐ[K] A), Function.Surjective p

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {s : Flavor} {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {ι : Type} [Finite ι]

namespace Aff

lemma of_ball (p : s.Ball ι K →ₐ[K] A) (h : Function.Surjective p) : Aff s K A :=
  ⟨ι, ‹_›, p, h⟩

lemma ball : Aff s K (s.Ball ι K) :=
  of_ball (.id _ _) Function.surjective_id

lemma of_surjective (h : Aff s K A) (f : A →ₐ[K] B) (hf : Function.Surjective f) : Aff s K B := by
  obtain ⟨_, _, p, hp⟩ := h
  exact of_ball (f.comp p) (hf.comp hp)

lemma quotient (h : Aff s K A) (I : Ideal A) : Aff s K (A ⧸ I) :=
  h.of_surjective _ (Ideal.Quotient.mkₐ_surjective K _)

variable [CompleteSpace K]

lemma noetherian (h : Aff s K A) : IsNoetherianRing A := by
  obtain ⟨_,_,p,hp⟩ := h
  exact isNoetherianRing_of_surjective _ _ p.toRingHom hp

lemma finite (h : Aff s K A) (ha : IsField A) : FiniteDimensional K A := by
  obtain ⟨_,_,p,hp⟩ := h
  exact s.finite_field ha p hp

lemma finite_max (h : Aff s K A) (m : Ideal A) (hm : m.IsMaximal) :
    FiniteDimensional K (A ⧸ m) :=
  (h.quotient m).finite (by let := Ideal.Quotient.field m; exact Field.toIsField _)

lemma detect (h : Aff s K A) {x y : A}
    (eq : ∀ {D : Type} [CommRing D] [Algebra K D] [FiniteDimensional K D]
      (p : A →ₐ[K] D) (l : D →ₗ[K] K), l (p x) = l (p y)) : x = y := by
  have := h.noetherian
  exact finite_test h.finite_max eq

lemma hom_ext (h : Aff s K A) {t : Flavor} {p q : t.Ball ι K →ₐ[K] A}
    (hx : ∀ i, p (t.X i) = q (t.X i)) : p = q := by
  have e : p.comp t.poly = q.comp t.poly :=
    MvPolynomial.algHom_ext (by simpa)
  refine AlgHom.ext fun f => h.detect (fun w l => ?_)
  have hc := isClosed_eq (t.testsContinuous _ (w.comp p) l) (t.testsContinuous _ (w.comp q) l)
  exact t.poly_dense.induction_on f hc
    (fun g => congrArg (l ∘ w) (DFunLike.congr_fun e g))

lemma isClosed_ker (h : Aff s K A) {t : Flavor} (f : t.Ball ι K →ₐ[K] A) :
    IsClosed (RingHom.ker f : Set (t.Ball ι K)) := by
  refine isClosed_of_closure_subset (fun x hx => ?_)
  rw [SetLike.mem_coe, RingHom.mem_ker]
  refine h.detect fun p l => closure_minimal ?_
    (isClosed_eq (t.testsContinuous _ (p.comp f) l) continuous_const) hx
  exact fun y hy => congrArg (l ∘ p) (RingHom.mem_ker.mp hy)

end Aff

variable [CompleteSpace K]

instance (I : Ideal (s.Ball ι K)) : IsClosed (I : Set (s.Ball ι K)) := by
  have := (Aff.ball.quotient I).isClosed_ker (Ideal.Quotient.mkₐ K I)
  rwa [show RingHom.ker (Ideal.Quotient.mkₐ K I) = I from Ideal.mk_ker] at this

end OAI.NumberTheory.Transcendence.TateAlgebra
