module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Canvas.CanvasFiber
public import OAI.AlgebraicGeometry.Langlands.Berk.IsCurve.Curve
import OAI.AlgebraicGeometry.Langlands.Affinoid.Normalization
import OAI.AlgebraicGeometry.Langlands.FiniteModel

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Curves carrying a full rhyme
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands.Affinoid

namespace Cap
open Silk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {r : ℕ}


namespace Canvas

open AlgebraicGeometry.Langlands
open Berk
variable {n : ℕ}
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]

private lemma climb {L : Type} [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
    [IsAlgClosed L] (inj : Function.Injective (algebraMap A L))
    (ca : IsCurve A) (x : A →ₐ[K] K) (F : Canvas K r n) (y : Vec r A) :
    ∃ (B : AffinoidAlg K) (f : A →ₐ[K] B), ∃ z, IsCurve B ∧ f.Finite ∧ Function.Injective f ∧
      (∃ w : B →ₐ[K] K, w.comp f = x) ∧ F.Rhyme (f ∘ y) z ∧
      ∀ a, F.Shows a y → ∃ i, z i = f ∘ a := by
  let g := IsScalarTower.toAlgHom K A L
  obtain ⟨z,hz,ez⟩ := F.rhyme (g ∘ y)
  let S := Set.range (fun ij : Fin (n^r) × Fin r => z ij.1 ij.2)
  let C := Algebra.adjoin A S
  have int : ∀ t ∈ S, IsIntegral A t := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact Shows.integral y _ (hz.shows i) j
  have : Module.Finite A C := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) int
  let t := IsScalarTower.toAlgHom K A C
  have ht : t.Finite := by exact RingHom.finite_algebraMap.mpr ‹_›
  have hi : Function.Injective t := fun _ _ e => inj (congrArg Subtype.val e)
  let u i j : C := ⟨z i j, Algebra.subset_adjoin ⟨(i,j),rfl⟩⟩
  have hu : F.Rhyme (t ∘ y) u :=
    Rhyme.of_map (C.val.restrictScalars K) Subtype.val_injective hz
  have lift (a) (h : F.Shows a y) : ∃ i, u i = t ∘ a := by
    obtain ⟨i,e⟩ := ez _ (h.map g)
    exact ⟨i, funext fun _ => Subtype.ext (congrFun e _)⟩
  let M := AffinoidModel.ofFinite t ht
  let := M.normed
  let := M.alg
  have := M.ultra
  have := M.complete
  have := M.aff
  have ker := (RingHom.injective_iff_ker_eq_bot (f := t)).mp hi
  obtain ⟨v,hv⟩ := exists_pt_of_finite t ht x (ker ▸ bot_le)
  obtain ⟨B,k,hk,jk,cb,w,ew⟩ := exists_curve_of_dominance ca t ht v
    ⟨⊥, inferInstance, bot_le, ker⟩
  refine ⟨B, k.comp t, _, cb, hk.comp ht, jk, ⟨w,by rw [←AlgHom.comp_assoc, ew,hv]⟩,
    hu.map k, fun a h => ?_⟩
  obtain ⟨i,e⟩ := lift a h
  exact ⟨i, congrArg (k ∘ ·) e⟩

lemma sing (ca : IsCurve A) (x : A →ₐ[K] K) {F : Canvas K r n} (y : Vec r A)
    {w} (hw : F.Rhyme (x ∘ y) w) :
    ∃ (B : AffinoidAlg K) (f : A →ₐ[K] B) (v : B →ₐ[K] K), ∃ z,
      IsCurve B ∧ f.Finite ∧ Function.Injective f ∧ v.comp f = x ∧
      F.Rhyme (f ∘ y) z ∧ (∀ i, v ∘ z i = w i) ∧
      ∀ a, F.Shows a y → ∃ i, z i = f ∘ a := by
  have := ca.domain
  let L := AlgebraicClosure (FractionRing A)
  have inj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) L]
    exact (algebraMap (FractionRing A) L).injective.comp (IsFractionRing.injective A _)
  obtain ⟨B,f,z,c,hf,jf,⟨v,rfl⟩,hz,ez⟩ := climb inj ca x F y
  obtain ⟨e,p⟩ := hw.unique (hz.map v)
  refine ⟨B,f,v,_,c,hf,jf,rfl,hz.perm e, fun i => congrFun p i, fun a h => ?_⟩
  obtain ⟨i,hi⟩ := ez a h
  exact ⟨e.symm i,by simpa⟩

lemma verse (ca : IsCurve A) (x : A →ₐ[K] K) {F : Canvas K r n} (y : Vec r A)
    {w} (hw : F.Rhyme (x ∘ y) w) (a) (ha : F.Shows a y)
    (i) (hi : x ∘ a = w i) :
    ∃ (B : AffinoidAlg K) (f : A →ₐ[K] B) (v : B →ₐ[K] K), ∃ z,
      IsCurve B ∧ f.Finite ∧ Function.Injective f ∧ v.comp f = x ∧
      F.Rhyme (f ∘ y) z ∧ (∀ j, v ∘ z j = w j) ∧ z i = f ∘ a := by
  obtain ⟨B,f,v,z,c,hf,jf,rfl,hz,ez,es⟩ := sing ca x y hw
  obtain ⟨j,hj⟩ := es a ha
  have eq : w j = w i := by rw [← ez j,hj]; exact hi
  refine ⟨B,f,v,_,c,hf,jf,rfl,hz.perm (Equiv.swap i j),fun k => ?_,by simpa⟩
  rw [Function.comp_apply,ez]
  by_cases u : k = i
  · rw [u, Equiv.swap_apply_left, eq]
  by_cases t : k = j
  · rw [t, Equiv.swap_apply_right, eq]
  rw [Equiv.swap_apply_of_ne_of_ne u t]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Canvas
