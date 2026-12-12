module

public import OAI.NumberTheory.Transcendence.Arith.Local.Unramified
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.Algebra.Algebra.Subalgebra.Directed

/-!
# Formal étaleness of unramified extensions

If L is algebraic over the p-adics and satisfies the unramified norm
condition, then `integers L` is formally étale over the p-adic integers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField IsLocalRing


open Algebra in
/-- A directed union of formally étale subalgebras is formally étale. -/
theorem formallyEtale_of_directed {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (S : ι → Subalgebra R A) (hd : Directed (· ≤ ·) S)
    (hall : ∀ x : A, ∃ i, x ∈ S i) (he : ∀ i, FormallyEtale R (S i)) :
    FormallyEtale R A := by
  rw [FormallyEtale.iff_comp_bijective]
  intro B _ _ I hI
  have hb (i : ι) := FormallyEtale.comp_bijective R (S i) I hI
  constructor
  · intro f g h
    apply AlgHom.ext
    intro x
    obtain ⟨i, hi⟩ := hall x
    have e : f.comp (S i).val = g.comp (S i).val :=
      (hb i).1 (congrArg (·.comp (S i).val) h)
    exact DFunLike.congr_fun e ⟨x, hi⟩
  · intro f
    have : Nonempty ι := ⟨(hall 0).choose⟩
    have ht : (⨆ i, S i) = ⊤ := by
      refine top_unique fun x _ => ?_
      obtain ⟨i, hi⟩ := hall x
      exact le_iSup S i hi
    choose g hg using fun i => (hb i).2 (f.comp (S i).val)
    have hc (i j) (h : S i ≤ S j) : g i = (g j).comp (Subalgebra.inclusion h) := by
      apply (hb i).1
      rw [← AlgHom.comp_assoc, hg i, hg j]
      rfl
    refine ⟨(Subalgebra.iSupLift S hd g hc ⊤ ht.ge).comp
      Subalgebra.topEquiv.symm.toAlgHom, AlgHom.ext fun x => ?_⟩
    obtain ⟨i, hi⟩ := hall x
    rw [AlgHom.comp_apply, AlgHom.comp_apply,
      Subalgebra.iSupLift_of_mem (i := i) (hx := hi)]
    exact DFunLike.congr_fun (hg i) ⟨x, hi⟩

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
  [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

theorem UnramNorm.etale [FiniteDimensional ℚ_[p] K] (h : UnramNorm p K) :
    Algebra.Etale ℤ_[p] (integers K) := by
  have : Finite (ResidueField ℤ_[p]) := Finite.of_equiv _ PadicInt.residueField.symm.toEquiv
  have : Finite (res K) := Module.finite_of_finite (res ℚ_[p])
  have : Algebra.FormallyUnramified ℤ_[p] (integers K) :=
    Algebra.FormallyUnramified.of_map_maximalIdeal (by
      rw [h.maximalIdeal_eq, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span,
        Set.image_singleton, map_natCast])
  have : Algebra.FinitePresentation ℤ_[p] (integers K) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

theorem UnramNorm.formallyEtale [Algebra.IsAlgebraic ℚ_[p] K] (h : UnramNorm p K) :
    Algebra.FormallyEtale ℤ_[p] (integers K) := by
  let I := { F : IntermediateField ℚ_[p] K // FiniteDimensional ℚ_[p] F }
  let f (i : I) := IsScalarTower.toAlgHom ℤ_[p] (integers i.val) (integers K)
  refine formallyEtale_of_directed (fun i => (f i).range) ?_ ?_ ?_
  · have mono : Monotone (fun i => (f i).range) := by
      intro i j hij
      rintro _ ⟨x, rfl⟩
      change i.val ≤ j.val at hij
      exact ⟨⟨⟨x.val.val, hij x.val.prop⟩, x.prop⟩, rfl⟩
    rintro ⟨F, hF⟩ ⟨E, hE⟩
    exact ⟨⟨F ⊔ E, inferInstance⟩, mono (show F ≤ F ⊔ E from le_sup_left),
      mono (show E ≤ F ⊔ E from le_sup_right)⟩
  · intro x
    obtain ⟨F, hF, hs⟩ := exists_finite_int_cover p {x} (Set.finite_singleton x)
    exact ⟨⟨F, hF⟩, hs (Set.mem_singleton x)⟩
  · intro i
    have := i.prop
    have := (h.of_extension (K := i.val)).etale
    exact Algebra.FormallyEtale.of_equiv (AlgEquiv.ofInjective (f i)
      (fun x y he => Subtype.ext (Subtype.ext (congrArg (fun z : integers K => z.val) he))))

instance : Algebra.FormallyEtale ℤ_[p] (integers (unram p)) :=
  (unramNorm_unram p).formallyEtale

end OAI.NumberTheory.Transcendence.Arith.Local
