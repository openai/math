module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceSpec
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import Mathlib.RingTheory.IntegralClosure.GoingDown

/-! # Going down and coheight -/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Surface

variable {X Y : Scheme.{0}}

lemma exists_max (x : X) : ∃ η, x ≤ η ∧ IsMax η := by
  obtain ⟨η, m, h⟩ := Scheme.component_iff.mp (irreducibleComponent_mem_irreducibleComponents x)
  refine ⟨η, specializes_iff_mem_closure.mpr ?_, m⟩
  rw [h]
  exact mem_irreducibleComponent

lemma max_eq {x y : X} (hx : IsMax x) (h : x ≤ y) : x = y :=
  (Specializes.antisymm (hx h) h).eq

lemma generic_max [IrreducibleSpace X] : IsMax (genericPoint X) :=
  fun y _ => genericPoint_specializes y

lemma max_generic [IrreducibleSpace X] {x : X} (hx : IsMax x) : x = genericPoint X :=
  max_eq hx (genericPoint_specializes _)

lemma max_of_flat (f : X ⟶ Y) [Flat f] {x : X} (hx : IsMax x) : IsMax (f x) := by
  intro y h
  obtain ⟨x', h', rfl⟩ := Flat.generalizingMap f h
  exact Specializes.map (hx h') f.continuous

private lemma existsIntegral [IsAffine X] (x : X) :
    ∃ (A : CommRingCat) (_ : IsDomain A) (i : Sp A ⟶ X), IsFinite i ∧ x ∈ Set.range i := by
  let p : PrimeSpectrum Γ(X, ⊤) := X.isoSpec.hom x
  let A := Γ(X, ⊤) ⧸ p.asIdeal
  let j := Sp.map (Ideal.Quotient.mk p.asIdeal)
  have : IsFinite j := (IsFinite.SpecMap_iff _).mpr
    (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)
  refine ⟨CommRingCat.of A, inferInstanceAs (IsDomain A), j ≫ X.isoSpec.inv,
    inferInstance, ⟨(⊥ : PrimeSpectrum A), ?_⟩⟩
  have e : j (⊥ : PrimeSpectrum A) = X.isoSpec.hom x := by
    apply PrimeSpectrum.ext
    change RingHom.ker (Ideal.Quotient.mk _) = p.asIdeal
    simp
  erw [Scheme.Hom.comp_apply, e, ← Scheme.Hom.comp_apply, X.isoSpec.hom_inv_id]
  rfl

variable {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]

private lemma down {A : CommRingCat} [IsDomain A] (f : Sp A ⟶ Sp R) [IsFinite f]
    (d : DenseRange f) : GeneralizingMap f := by
  obtain ⟨g, rfl⟩ : ∃ g, Spec.map g = f := ⟨_, Spec.map_preimage f⟩
  let : Algebra R A := g.hom.toAlgebra
  have : Module.Finite R A := (IsFinite.SpecMap_iff g).mp inferInstance
  have : FaithfulSMul R A := by
    rw [faithfulSMul_iff_algebraMap_injective, RingHom.injective_iff_ker_eq_bot]
    have : RingHom.ker (algebraMap R A) ≤ nilradical R :=
      (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mp d
    simpa using this
  change GeneralizingMap (PrimeSpectrum.comap (algebraMap R A))
  exact Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp inferInstance

private lemma down' (f : X ⟶ Sp R) [IsFinite f] (hf : ∀ x, IsMax x → IsMax (f x)) :
    GeneralizingMap f := by
  intro x y h
  obtain ⟨η, le, m⟩ := exists_max x
  have := isAffine_of_isAffineHom f
  obtain ⟨A, _, i, _, t, e⟩ := existsIntegral η
  have d : DenseRange (i ≫ f) := by
    intro z
    refine closure_mono (Set.singleton_subset_iff.mpr ?_) (genericPoint_specializes z).mem_closure
    refine ⟨t, ?_⟩
    rw [Scheme.Hom.comp_apply, e]
    exact max_generic (hf η m)
  rw [← e] at le
  obtain ⟨_, _, rfl⟩ := i.isClosedMap.specializingMap le
  obtain ⟨w, hw, rfl⟩ := down _ d (a := _) h
  exact ⟨i w, hw.map i.continuous, rfl⟩

lemma max_of_inj (f : X ⟶ Y) [UniversallyInjective f] {x : X} (hx : IsMax (f x)) : IsMax x := by
  intro z h
  rw [f.injective (max_eq hx (show f x ≤ f z from Specializes.map h f.continuous))]

lemma generalizes (f : X ⟶ Y) [IsFinite f] (n : IsNormal Y)
    (hf : ∀ x, IsMax x → IsMax (f x)) : GeneralizingMap f := by
  intro x y h
  let i := (Y.ptOs (f x)).hom
  obtain ⟨_, _⟩ := n (f x)
  obtain ⟨w, e, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := i) x _
    (Scheme.fromSpecStalk_closedPoint).symm
  have sq (t : ↥(pullback f i)) : f (pullback.fst f i t) = i (pullback.snd f i t) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  have gen : GeneralizingMap (pullback.snd f i) := by
    refine down' _ fun t ht => max_of_inj i ?_
    rw [← sq]
    exact hf _ (max_of_flat _ ht)
  rw [← e, sq] at h
  obtain ⟨_, h', rfl⟩ := Flat.generalizingMap i h
  obtain ⟨z, hz, rfl⟩ := gen h'
  exact ⟨_, (hz.map (pullback.fst f i).continuous).trans (specializes_of_eq e), sq z⟩

/-- Going down, expressed in terms of coheight. -/
lemma coheight (f : X ⟶ Y) [IsFinite f]
    (n : IsNormal Y) (hf : ∀ x, IsMax x → IsMax (f x)) (x : X) :
    Order.coheight (f x) = Order.coheight x := by
  symm
  refine Order.coheight_eq_of_strictMono f f.strictMono_of_locallyQuasiFinite ?_ _
  intro a b h
  obtain ⟨a', ha, rfl⟩ := generalizes f n hf h.le
  exact ⟨_, lt_of_le_not_ge ha (fun h' => h.not_ge (Specializes.map h' f.continuous)), rfl⟩

end OAI.NumberTheory.Transcendence.Modularity.LLC.Surface
