module

import Mathlib.Algebra.MvPolynomial.Funext

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgActions
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgCohomSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIEquiv

/-!
# The actions and projective equivalence

We give a lifting criterion for equation schemes in terms of
vanishing of sections, then formal consequences: both variable
and equation action lift; in the graded settings with computed
cohomology there are converses involving ideal membership; lift
descends field extension.

For equal-degree formats, over an infinite field and given the
cohomology calculation, lift is equivalent to transformation by
a constant invertible matrix. Here we give a general GL-linear
algebra argument to pass from equality of spans (no regularity).
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns

variable {P : Format} {R K L : Type} [CommRing R] [Field K] [Field L]

section

variable (f w : Eqns P R) (g : GL P.J R)

private theorem pol_subVar (A : Matrix P.J P.J R) (p) :
    f.pol (subVar A p) = f.scheme.π.polyRaw (A.map f.scheme.π.spCoord *ᵥ f.coord) p := by
  refine DFunLike.congr_fun (show f.pol.comp (subVar A).toRingHom = _ from ?_) p
  ext : 1
  · exact RingHom.ext fun c => by simp
  · simp [mulX_apply]; rfl

open Limits

private abbrev pr (a : f.scheme ⟶ PSpace.rel P.J (Sp R)) :
    f.scheme.X ⟶ Sp R ⨯ PSpace P.J := a.hom

private theorem transform_zero {p : MvPolynomial P.J R} {d} (hp : p.IsHomogeneous d) :
    (f.pr (f.ι ≫ PSpace.relGL g)).rawMap (PSpace.poly p) = 0 ↔
      f.pol (subVar g.val p) = 0 := by
  let a := f.ι ≫ PSpace.relGL g
  have h : PSpace.HasCoords (f.ι.hom ≫ PSpace.relSnd _ _) f.coord :=
    (PSpace.hasCoords_relX _).comp f.ι.hom
  obtain ⟨u,e⟩ := (h.comp_relGL g).exists_scale ((PSpace.hasCoords_relX _).comp a.hom)
  rw [pol_subVar, PSpace.rawMap_poly]
  rw [show f.pr a ≫ Limits.prod.fst = f.scheme.π from a.over]
  rw [← funext e, Scheme.Hom.polyRaw_scale _ _ hp]
  exact (u.isUnit.pow d).mul_right_eq_zero

theorem Lift.pol_zero {f w : Eqns P R} {g : GL P.J R}
    (h : f.Lift w g) (i) : f.pol (subVar g.val (w i)) = 0 := by
  obtain ⟨e,he⟩ := h
  rw [← transform_zero _ _ (w.homog i), he]
  change (e.hom.hom ≫ w.project).rawMap _ = _
  rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, rawMap_poly, pol_self, map_zero]
private theorem half (h : ∀ i, f.pol (subVar g.val (w i)) = 0) :
    ∃ b, f.ι ≫ PSpace.relGL g = b ≫ w.ι := by
  let a := f.ι ≫ PSpace.relGL g
  have hk : w.ι.hom.ker ≤ a.hom.ker := by
    rw [ker_ι]
    exact (PSpace.zeroIdeal_le_ker_iff _ _ (f.pr a)).mpr fun i =>
      (f.transform_zero g (w.homog i)).mpr (h i)
  refine ⟨⟨IsClosedImmersion.lift _ _ hk, ?_⟩,
    SFT.Hom.ext (IsClosedImmersion.lift_fac _ _ hk).symm⟩
  rw [← w.ι.over, ← Category.assoc, IsClosedImmersion.lift_fac, a.over]

theorem lift_of_pol_zero
    (h : ∀ i, f.pol (subVar g.val (w i)) = 0)
    (k : ∀ i, w.pol (subVar g⁻¹.val (f i)) = 0) :
    f.Lift w g := by
  obtain ⟨a,ha⟩ := f.half w g h
  obtain ⟨b,hb⟩ := w.half f g⁻¹ k
  refine ⟨⟨a,b,?_,?_⟩,ha⟩
  · rw [← cancel_mono f.ι, Category.assoc, ← hb, ← Category.assoc, ← ha]
    simp
  · rw [← cancel_mono w.ι, Category.assoc, ← ha, ← Category.assoc, ← hb]
    simp

theorem lift_of_ideal (e : f.ideal = w.ideal) : f.Lift w 1 := by
  apply lift_of_pol_zero
  · intro i
    rw [Units.val_one, subVar_one]
    exact f.ideal_le_ker (by rw [e]; exact Ideal.subset_span (Set.mem_range_self i))
  · intro i
    rw [inv_one, Units.val_one, subVar_one]
    exact w.ideal_le_ker (by rw [← e]; exact Ideal.subset_span (Set.mem_range_self i))

theorem Lift.ideal_le {f w : Eqns P R} (h : f.Lift w 1) (hf : f.Cohom) :
    w.ideal ≤ f.ideal :=
  Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i =>
    hf.kernel (w.homog i) (by simpa [subVar_one] using h.pol_zero i))

theorem lift_changeVar : (changeVar P g.val f).Lift f g :=
  lift_of_pol_zero _ _ _ (fun i => (changeVar P g.val f).pol_self i)
    (fun i => by rw [changeVar_apply, ← subVar_mul, Units.mul_inv, subVar_one, pol_self])

theorem lift_mix {A : mixers P R} (h : IsUnit A) : (mix A f).Lift f 1 :=
  lift_of_ideal _ _ (mix_ideal _ _ h)

theorem Lift.membership {f w : Eqns P R} {g : GL P.J R} (h : f.Lift w g) (hf : f.Cohom) (i) :
    subVar g.val (w i) ∈ f.ideal :=
  hf.kernel (homog_subVar _ (w.homog i)) (h.pol_zero i)

end

section Descent

open Matrix.GeneralLinearGroup

private theorem flat_inj {Y Z : Scheme.{0}} (u : Y ⟶ Z) [Surjective u] [Flat u] :
    Function.Injective u.rawMap := by
  intro s t h
  funext z
  obtain ⟨y,rfl⟩ := u.surjective z
  let := (u.mapOs y).toAlgebra
  let +zeta A := Z.Os (u y)
  let +zeta B := Y.Os y
  have : Module.Flat A B := Flat.stalkMap u y
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (u.mapOs y))
  have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective A B (congrFun h y)

private theorem pol_zero_of_map
    {f w : Eqns P K} {g : GL P.J K} (a : K →+* L)
    (h : (f.map a).Lift (w.map a) (Matrix.GeneralLinearGroup.map a g)) (i) :
    f.pol (subVar g.val (w i)) = 0 := by
  have hs : Surjective (Sp.map a) := ⟨fun _ => ⟨Classical.ofNonempty, Subsingleton.elim ..⟩⟩
  have hf : Flat (Sp.map a) :=
    letI := a.toAlgebra
    Flat.SpecMap_iff.mpr (show Module.Flat K L from inferInstance)
  have : Surjective (f.cart a rfl).hom := MorphismProperty.of_isPullback (f.cart a rfl).pb.flip hs
  have : Flat (f.cart a rfl).hom := MorphismProperty.of_isPullback (f.cart a rfl).pb.flip hf
  apply flat_inj (f.cart a rfl).hom
  rw [cart_pol, map_subVar, map_zero]
  exact h.pol_zero i

theorem lift_of_map_field
    {f w : Eqns P K} {g : GL P.J K} (a : K →+* L)
    (h : (f.map a).Lift (w.map a) (Matrix.GeneralLinearGroup.map a g)) :
    f.Lift w g :=
  lift_of_pol_zero _ _ _ (pol_zero_of_map a h)
    (pol_zero_of_map a (by rw [map_inv]; exact h.symm))

end Descent

section EqualDegree

open MvPolynomial
variable {f w : Eqns P K} {g : GL P.J K}

private def value (f : Eqns P K) (x : P.J → K) (i) := eval x (f i)

private theorem eval_mat (hd : ∀ i j, P.d i = P.d j)
    (h : f.Lift w g) (hf : f.Cohom) :
    ∃ A : Matrix P.I P.I K, ∀ x, w.value (g.val *ᵥ x) = A *ᵥ f.value x := by
  choose a _ e using fun i => f.exists_row_low
    (homog_subVar _ (w.homog i)) (h.membership hf i) (fun j => (hd i j).le)
  refine ⟨.of a, fun x => funext fun i => ?_⟩
  simp only [value, ← eval_subVar, e, map_sum, smul_eq_C_mul, map_mul, eval_C]
  rfl

private theorem eval_gl (hd : ∀ i j, P.d i = P.d j)
    (h : f.Lift w g) (hf : f.Cohom) (hw : w.Cohom) :
    ∃ U : GL P.I K, ∀ x, w.value (g.val *ᵥ x) = U.val *ᵥ f.value x := by
  obtain ⟨A,ha⟩ := eval_mat hd h hf
  obtain ⟨B,hb⟩ := eval_mat hd h.symm hw
  let W := (B.toLin'.comp A.toLin').eqLocus LinearMap.id
  let a := A.toLin'.comp W.subtype
  have ha' (y : W) : B *ᵥ a y = y.val := y.property
  have hi : Function.Injective a :=
    fun y z e => Subtype.ext (by rw [← ha', ← ha', e])
  obtain ⟨u,hu⟩ := Submodule.exists_linearEquiv_restrict_eq (.ofInjective a hi)
  obtain ⟨U,hU⟩ := Matrix.GeneralLinearGroup.toLin.surjective (.ofLinearEquiv u)
  refine ⟨U, fun x => ?_⟩
  rw [ha]
  have hw : f.value x ∈ W := by
    change B *ᵥ (A *ᵥ f.value x) = f.value x
    rw [← ha, ← hb, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  change _ = (Matrix.GeneralLinearGroup.toLin U).val _
  rw [hU]
  exact hu ⟨_,hw⟩

variable [Infinite K]

private theorem pol_zero_of_eval (A : Matrix P.I P.I K)
    (h : ∀ x, w.value (g.val *ᵥ x) = A *ᵥ f.value x) (i) :
    f.pol (subVar g.val (w i)) = 0 := by
  have e : subVar g.val (w i) = ∑ j, C (A i j) * f j :=
    MvPolynomial.funext fun x => by
      simp only [eval_subVar, map_sum, map_mul, eval_C]
      exact congrFun (h x) i
  simp [e, pol_self]

theorem lift_iff_equal_degree (hd : ∀ i j, P.d i = P.d j)
    (hf : f.Cohom) (hw : w.Cohom) (g : GL P.J K) :
    f.Lift w g ↔ ∃ A : GL P.I K, ∀ (x : P.J → K) i,
      eval (g.val *ᵥ x) (w i) = (A.val *ᵥ fun j => eval x (f j)) i := by
  constructor
  · intro h
    obtain ⟨A,ha⟩ := eval_gl hd h hf hw
    exact ⟨A, fun x => congrFun (ha x)⟩
  · rintro ⟨A,ha⟩
    have h (x) : w.value (g.val *ᵥ x) = A.val *ᵥ f.value x := funext (ha x)
    refine lift_of_pol_zero _ _ _ (pol_zero_of_eval _ h) (pol_zero_of_eval A⁻¹.val ?_)
    intro x
    have t := h (g⁻¹.val *ᵥ x)
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at t
    rw [t, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

end EqualDegree
end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns
