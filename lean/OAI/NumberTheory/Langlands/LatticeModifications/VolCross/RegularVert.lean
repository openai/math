module

public import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.Branches
import OAI.NumberTheory.Langlands.AG.BShortOps
import OAI.NumberTheory.Langlands.GrassChart
import Mathlib.Algebra.Polynomial.Monic

/-!
# Exceptional equation in the vertical branch is regular

The hyperplane equation on a PB from a subline is a non-zero-divisor.
Deform a point over a local ring with equation c non-unit: in frames,
deform its quotient linearly so the new equation is c+t.
-/

noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open AG Space QC

variable {k : Type} [Field k] {U T : Space k}
variable {A B : CommAlgCat.{0} k} {m : ℕ}

open Inc

variable {M : QC U}

lemma deform_lift {ι : A ⟶ B} {ε : B ⟶ A} (he : ι ≫ ε = 𝟙 _)
    (x : ProjB M A) (d : (taut M).Frame x)
    (q' : M.obj (U.map ι x.base) →ₗ[B] B)
    (hq : ∀ v, ε (q' (M.map ι rfl v)) = d.coeff ((Grass.q M 1).app x v))
    (p : QuotientPoint B (M.obj (U.map ι x.base)) 1) (hp : p.kernel = q'.ker) :
    (ProjB M).map ε ⟨_, p⟩ = x := by
  have e : U.map ε (U.map ι x.base) = x.base := by
    rw [← U.map_comp, he, U.map_id]
  have ret (v) : M.map ε e (M.map ι rfl v) = v := by
    rw [M.map_map]
    simp only [he, M.map_id]
  let q : M.obj x.base →ₗ[A] A := d.coeffL.toLinearMap.comp ((Grass.q M 1).appL x)
  have h (v : M.obj (U.map ι x.base)) :
      ε (q' v) = q (M.map ε e v) := by
    induction v using (M.isBC ι rfl).inductionOn with
    | mem => rw [mapL_apply, ret]; exact hq _
    | add _ _ hv hw =>
      rw [map_add, map_add, hv, hw, map_add', map_add]
    | smul _ _ hv =>
      rw [map_smul, smul_eq_mul, map_mul, hv, map_smul', map_smul, smul_eq_mul]
  refine Grass.map_eq_iff.mpr ⟨e, QuotientPoint.eq_of_le ?_⟩
  change spanMap (M.mapL ε e) p.kernel ≤ x.pt.kernel
  rw [hp, spanMap_le, ← Grass.ker_q]
  intro v hv
  change (Grass.q M 1).app x (M.map ε e v) = 0
  apply d.coeff_injective
  refine ((h v).symm.trans ?_).trans d.coeff_zero.symm
  rw [show q' v = 0 from hv, map_zero]

open Polynomial in
lemma shift (a : A) :
    ∃ (B : CommAlgCat.{0} k) (ι : A ⟶ B) (ε : B ⟶ A) (t : B),
      ι ≫ ε = 𝟙 _ ∧ ε t = 0 ∧ IsRegular (t + ι a) := by
  let B := CommAlgCat.of k (Polynomial A)
  let ι : A ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Polynomial A))
  let ε : B ⟶ A := CommAlgCat.ofHom ((aeval (R := A) (0 : A)).restrictScalars k)
  refine ⟨B, ι, ε, X, ?_, aeval_X _, (monic_X_add_C a).isRegular⟩
  ext v
  exact aeval_C ..

lemma perturb [IsLocalRing A] {x : U A}
    (q η : M.obj x →ₗ[A] A) (hs : Function.Surjective q)
    (n : M.obj x) (hc : ¬ IsUnit (q n)) (hη : η n = 1) :
    ∃ (B : CommAlgCat.{0} k) (ι : A ⟶ B) (ε : B ⟶ A)
      (q' : M.obj (U.map ι x) →ₗ[B] B),
      Function.Surjective q' ∧ ι ≫ ε = 𝟙 _ ∧
      (∀ v, ε (q' (M.map ι rfl v)) = q v) ∧
      IsRegular (q' (M.map ι rfl n)) := by
  obtain ⟨B, ι, ε, t, he, ht, hr⟩ := shift (q n)
  let i := ι.hom.toRingHom.toSemilinearMap
  obtain ⟨q', hq, -⟩ :=
    M.isBC ι rfl (t • (i.comp η) + i.comp q)
  change ∀ v, q' (M.map ι rfl v) = t * ι (η v) + ι (q v) at hq
  refine ⟨B, ι, ε, q', ?_, he, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hs 1
    let v := u - η u • n
    have un : IsUnit (q v) := by
      dsimp only [v]
      rw [map_sub, map_smul, hu, smul_eq_mul]
      refine IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ?_
      exact fun h => hc (isUnit_of_mul_isUnit_right h)
    have h0 : η v = 0 := by
      dsimp only [v]; rw [map_sub, map_smul, hη, smul_eq_mul, mul_one, sub_self]
    have un' : IsUnit (q' (M.map ι rfl v)) := by
      rw [hq, h0, map_zero, mul_zero, zero_add]
      exact un.map _
    obtain ⟨r, hr⟩ := isUnit_iff_exists_inv'.mp un'
    intro b
    refine ⟨(b * r) • M.map ι rfl v, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, hr, mul_one]
  · intro v
    rw [hq, map_add, map_mul, ht, zero_mul, zero_add]
    exact ConcreteCategory.congr_hom he (q v)
  · rw [hq, hη, map_one, mul_one]
    exact hr

/-- The universal hyperplane from a subline is regular. -/
lemma hyperplane (L : Line U) {N : QC U} {i : L.sheaf ⟶ M} {p : M ⟶ N}
    (h : BShort i p) :
    RegularMap (L.pull (Grass.π M 1)) (taut M)
      ((QC.pull (Grass.π M 1)).map i ≫ Grass.q M 1) := by
  intro A _ x
  obtain ⟨d⟩ := Line.Frame.nonempty (taut M) x
  obtain ⟨e⟩ := Line.Frame.nonempty L x.base
  let q : M.obj x.base →ₗ[A] A := d.coeffL.toLinearMap.comp ((Grass.q M 1).appL x)
  let n := i.app x.base e.vec
  by_cases hc : IsUnit (q n)
  · exact ⟨A, 𝟙 _, x, ⟨e.coeffL⟩, d, (ProjB M).map_id _, hc.isRegular⟩
  have hs : Function.Surjective q := d.coeffL.surjective.comp (Grass.surjective_q M 1 x)
  obtain ⟨r, hr⟩ := h.exists_retraction x.base
  let η := e.coeffL.toLinearMap.comp r
  have hη : η n = 1 := (congrArg e.coeff (hr e.vec)).trans e.coeff_vec
  obtain ⟨B, ι, ε, q', hs', he, hq, reg⟩ := perturb q η hs n hc hη

  let equiv := q'.quotKerEquivOfSurjective hs'
  let y : ProjB M B := ⟨U.map ι x.base, q'.ker, (HasRank.self B).equiv equiv.symm⟩
  refine ⟨B, ε, y, ⟨(e.map ι rfl).coeffL⟩, ⟨equiv⟩,
    deform_lift he x d q' hq y.pt rfl, ?_⟩
  change IsRegular (q' (i.app _ (e.map ι rfl).vec))
  rw [Line.Frame.vec_map, i.naturality]
  exact reg

public lemma Frame.Extension.regularVert {F : Frame m U} (R : F.Extension) :
    R.RegularVert :=
  hyperplane (F.y.X.pull F.z) (R.short.pull F.z)

end OAI.NumberTheory.Langlands.LatticeModifications.VolCross
