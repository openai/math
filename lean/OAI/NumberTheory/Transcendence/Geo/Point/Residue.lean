module

public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import Mathlib.AlgebraicGeometry.ResidueField

/-! # Residue points

Notation close to `Point.Local`, adapted to field-valued points.
`X.ptRes x` is the canonical point with values in `X.residueField x`.
`a.evalRes` is the map on residue fields for a field-valued point.

Also the `Sp` bridges: `Sp.osEquiv`, `Sp.resEquiv` for stalks and
residue fields of affines, compatible with `.ptOs` and `.ptRes`.
And field-of-definition criteria, including for pullbacks.

As with maps on stalks, when specifying the point in a dependent
expression such as the domain of `evalRes`, try the primed version
to avoid depending on defeq at non-default transparency.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {K L : Type u} [Field K] [Field L]
variable {R A : Type u} [CommRing R] [CommRing A]

namespace Scheme

/-- Residue ring hom from the stalk. -/
def res (X : Scheme.{u}) (x : X) : X.Os x →+* X.residueField x :=
  (X.residue x).hom

lemma res_surjective (x : X) : Function.Surjective (X.res x) :=
  X.residue_surjective _

instance (x : X) : IsLocalHom (X.res x) :=
  .of_surjective _ (res_surjective x)

lemma ker_res (x : X) : RingHom.ker (X.res x) = IsLocalRing.maximalIdeal (X.Os x) :=
  IsLocalRing.ker_residue (R := X.Os x)

lemma res_eq_zero_iff (x : X) (r : X.Os x) :
    X.res x r = 0 ↔ r ∈ IsLocalRing.maximalIdeal (X.Os x) := by
  rw [← ker_res]; rfl

lemma res_ne_zero_iff (x : X) (r : X.Os x) : X.res x r ≠ 0 ↔ IsUnit r :=
  isUnit_iff_ne_zero.symm.trans (isUnit_map_iff _ _)

/-- The canonical residue point. -/
def ptRes (X : Scheme.{u}) (x : X) : X.pt (X.residueField x) :=
  ⟨X.fromSpecResidueField x⟩

lemma ptRes_def (x : X) : X.ptRes x = (X.ptOs x).map (X.res x) := rfl

instance (x : X) : IsPreimmersion (X.ptRes x).hom :=
  inferInstanceAs (IsPreimmersion (X.fromSpecResidueField x))

lemma ptRes_map_injective (x : X) :
    Function.Injective ((X.ptRes x).map : (X.residueField x →+* A) → _) := by
  intro f g h
  rw [ptRes_def, pt.map_map, pt.map_map] at h
  ext r
  obtain ⟨a, rfl⟩ := res_surjective x r
  exact RingHom.congr_fun (ptOs_map_injective x h) a

namespace pt

@[simp] lemma support_ptRes (x : X) : (X.ptRes x).support = x :=
  fromSpecResidueField_apply ..

@[simp] lemma evalOs'_ptRes (x : X) :
    (X.ptRes x).evalOs' x (support_ptRes x) = X.res x :=
  ptOs_map_injective x (ptOs_map_evalOs' ..)

@[simp] lemma eval_ptRes (x : X) (s : X.Raw) :
    (X.ptRes x).eval s = X.res x (s x) := by
  rw [eval_def' _ x (support_ptRes _), evalOs'_ptRes]

/-- Evaluation on the residue field at a specified point. -/
def evalRes' (a : X.pt K) (x : X) (h : a.support = x) : X.residueField x →+* K :=
  IsLocalRing.ResidueField.lift (R := X.Os x) (a.evalOs' x h)

/-- Evaluation on the residue field. -/
def evalRes (a : X.pt K) : X.residueField a.support →+* K :=
  a.evalRes' _ rfl

lemma evalRes'_rfl (a : X.pt K) : a.evalRes' _ rfl = a.evalRes := rfl

lemma evalRes'_comp_res (a : X.pt K) (x : X) (h : a.support = x) :
    (a.evalRes' x h).comp (X.res x) = a.evalOs' x h := rfl

lemma evalRes_comp_res (a : X.pt K) :
    a.evalRes.comp (X.res a.support) = a.evalOs := rfl

@[simp] lemma ptRes_map_evalRes' (a : X.pt K) (x : X) (h : a.support = x) :
    (X.ptRes x).map (a.evalRes' x h) = a := by
  rw [ptRes_def, map_map, evalRes'_comp_res, ptOs_map_evalOs']

@[simp] lemma ptRes_map_evalRes (a : X.pt K) :
    (X.ptRes a.support).map a.evalRes = a :=
  ptRes_map_evalRes' a _ rfl

@[simp] lemma evalRes'_ptRes (x : X) :
    (X.ptRes x).evalRes' x (support_ptRes x) = RingHom.id _ :=
  ptRes_map_injective x ((ptRes_map_evalRes' ..).trans (map_id _).symm)

lemma evalRes'_map (a : X.pt K) (j : K →+* L) (x : X) (h : a.support = x) :
    (a.map j).evalRes' x ((support_map ..).trans h) = j.comp (a.evalRes' x h) := by
  apply ptRes_map_injective
  rw [ptRes_map_evalRes', ← map_map, ptRes_map_evalRes']

@[simp] lemma evalRes'_ptRes_map (x : X) (f : X.residueField x →+* K)
    (h : ((X.ptRes x).map f).support = x) :
    ((X.ptRes x).map f).evalRes' x h = f :=
  ptRes_map_injective x (ptRes_map_evalRes' ..)

lemma eval_eq_evalRes' (a : X.pt K) (x : X) (h : a.support = x) (s : X.Raw) :
    a.eval s = a.evalRes' x h (X.res x (s x)) :=
  eval_def' a x h s

lemma eval_eq_evalRes (a : X.pt K) (s : X.Raw) :
    a.eval s = a.evalRes (X.res a.support (s a.support)) := rfl

lemma eval_eq_zero_iff (a : X.pt K) (s : X.Raw) :
    a.eval s = 0 ↔ s a.support ∈ IsLocalRing.maximalIdeal (X.Os a.support) := by
  rw [eval_eq_evalRes, map_eq_zero, res_eq_zero_iff]

lemma eval_ne_zero_iff (a : X.pt K) (s : X.Raw) :
    a.eval s ≠ 0 ↔ IsUnit (s a.support) := by
  rw [eval_eq_evalRes, ne_eq, map_eq_zero]
  exact res_ne_zero_iff ..

lemma range_eval (a : X.pt K) : Set.range a.eval = Set.range a.evalRes := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    exact ⟨_, (eval_eq_evalRes ..).symm⟩
  rintro _ ⟨r, rfl⟩
  obtain ⟨z, rfl⟩ := res_surjective _ r
  obtain ⟨s, _, rfl⟩ := X.exists_regAt z
  exact ⟨s, eval_eq_evalRes ..⟩

lemma range_evalRes' (a : X.pt K) (x : X) (h : a.support = x) :
    Set.range (a.evalRes' x h) = Set.range a.eval := by
  subst x
  exact (range_eval a).symm

lemma mem_range_eval_iff (a : X.pt K) (k : K) :
    k ∈ Set.range a.eval ↔ ∃ s, X.RegAt a.support s ∧ a.eval s = k := by
  refine ⟨?_, fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩⟩
  rintro ⟨s, rfl⟩
  obtain ⟨t, ht, he⟩ := X.exists_regAt (s a.support)
  exact ⟨t, ht, a.eval_congr he⟩

/-- Field extension is injective on points. -/
lemma map_field_injective (j : K →+* L) :
    Function.Injective (fun a : X.pt K ↦ a.map j) := by
  intro a b h
  change a.map j = b.map j at h
  refine eq_of_eval a b ?_ (fun s ↦ j.injective ?_)
  · rw [← support_map a j, ← support_map b j, h]
  · rw [← eval_map, ← eval_map, h]

/-- Field of definition criterion, no finiteness hypotheses. -/
lemma exists_map_field_iff (j : K →+* L) (a : X.pt L) :
    (∃ b : X.pt K, b.map j = a) ↔ Set.range a.eval ⊆ Set.range j := by
  constructor
  · rintro ⟨b, rfl⟩ _ ⟨s, rfl⟩
    exact ⟨_, (eval_map ..).symm⟩
  rw [range_eval]
  intro h
  let e := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ he ↦ j.injective (congrArg Subtype.val he), j.rangeRestrict_surjective⟩
  let g := a.evalRes.codRestrict j.range fun r ↦ h ⟨r, rfl⟩
  let f := e.symm.toRingHom.comp g
  have hf : j.comp f = a.evalRes := RingHom.ext fun r ↦
    congrArg Subtype.val (e.apply_symm_apply (g r))
  exact ⟨(X.ptRes _).map f, by rw [map_map, hf, ptRes_map_evalRes]⟩

end pt

namespace Hom

variable (f : X ⟶ Y)

/-- Induced residue field map. -/
def mapRes (x : X) : Y.residueField (f x) →+* X.residueField x :=
  (f.residueFieldMap x).hom

/-- Induced residue field map at specified points. -/
def mapRes' (x : X) (y : Y) (h : f x = y) : Y.residueField y →+* X.residueField x :=
  h ▸ f.mapRes x

lemma mapRes'_rfl (x : X) : f.mapRes' x _ rfl = f.mapRes x := rfl

lemma mapRes_res (x : X) (r : Y.Os (f x)) :
    f.mapRes x (Y.res (f x) r) = X.res x (f.mapOs x r) := rfl

lemma mapRes'_res (x : X) (y : Y) (h : f x = y) (r : Y.Os y) :
    f.mapRes' x y h (Y.res y r) = X.res x (f.mapOs' x y h r) := by
  subst y
  exact f.mapRes_res x r

lemma pt_ptRes (x : X) :
    f.pt (X.ptRes x) = (Y.ptRes (f x)).map (f.mapRes x) :=
  Scheme.pt.ext (f.SpecMap_residueFieldMap_fromSpecResidueField x).symm

lemma pt_ptRes' (x : X) (y : Y) (h : f x = y) :
    f.pt (X.ptRes x) = (Y.ptRes y).map (f.mapRes' x y h) := by
  subst y
  exact f.pt_ptRes x

lemma id_mapRes (x : X) : (𝟙 X : X ⟶ X).mapRes x = RingHom.id _ :=
  congrArg CommRingCat.Hom.hom (residueFieldMap_id x)

lemma id_mapRes' (x : X) : (𝟙 X : X ⟶ X).mapRes' x x rfl = RingHom.id _ :=
  id_mapRes x

lemma comp_mapRes (g : Y ⟶ Z) (x : X) :
    (f ≫ g).mapRes x = (f.mapRes x).comp (g.mapRes (f x)) :=
  congrArg CommRingCat.Hom.hom (residueFieldMap_comp ..)

lemma comp_mapRes' (g : Y ⟶ Z) (x : X) (y : Y) (z : Z) (h : f x = y) (i : g y = z) :
    (f ≫ g).mapRes' x z ((congrArg g h).trans i) =
      (f.mapRes' x y h).comp (g.mapRes' y z i) := by
  subst y z
  exact comp_mapRes ..

lemma bijective_mapRes_of_surjective {x : X} (hf : Function.Surjective (f.mapOs x)) :
    Function.Bijective (f.mapRes x) := by
  refine ⟨(f.mapRes x).injective, fun k ↦ ?_⟩
  obtain ⟨a, rfl⟩ := res_surjective x k
  obtain ⟨r, rfl⟩ := hf a
  exact ⟨_, f.mapRes_res x r⟩

lemma bijective_mapRes [SurjectiveOnStalks f] (x : X) :
    Function.Bijective (f.mapRes x) :=
  f.bijective_mapRes_of_surjective (SurjectiveOnStalks.stalkMap_surjective f x)

lemma bijective_mapRes' [SurjectiveOnStalks f] (x : X) (y : Y) (h : f x = y) :
    Function.Bijective (f.mapRes' x y h) := by
  subst y
  exact f.bijective_mapRes x

end Hom

namespace pt

lemma evalRes'_pt (f : X ⟶ Y) (a : X.pt K) (x : X) (y : Y)
    (h : a.support = x) (k : f x = y) :
    (f.pt a).evalRes' y ((congrArg f h).trans k) =
      (a.evalRes' x h).comp (f.mapRes' x y k) := by
  subst x y
  change (f.pt a).evalRes = a.evalRes.comp (f.mapRes a.support)
  apply ptRes_map_injective
  calc
    _ = f.pt a := ptRes_map_evalRes _
    _ = f.pt ((X.ptRes a.support).map a.evalRes) := congrArg f.pt (ptRes_map_evalRes a).symm
    _ = (f.pt (X.ptRes a.support)).map a.evalRes := pt_map _ _ _
    _ = ((Y.ptRes (f a.support)).map (f.mapRes a.support)).map a.evalRes :=
      congrArg (fun x => x.map a.evalRes) (f.pt_ptRes a.support)
    _ = _ := map_map _ _ _

lemma evalRes_pt (f : X ⟶ Y) (a : X.pt K) :
    (f.pt a).evalRes = a.evalRes.comp (f.mapRes a.support) :=
  evalRes'_pt f a _ _ rfl rfl

lemma range_eval_pt_subset (f : X ⟶ Y) (a : X.pt K) :
    Set.range (f.pt a).eval ⊆ Set.range a.eval := by
  rintro _ ⟨s, rfl⟩
  exact ⟨_, (eval_pt ..).symm⟩

lemma range_eval_pt_eq_iff (f : X ⟶ Y) (a : X.pt K) :
    Set.range (f.pt a).eval = Set.range a.eval ↔ Function.Surjective (f.mapRes a.support) := by
  rw [← range_evalRes' _ (f a.support) rfl, range_eval a,
    evalRes'_pt _ _ _ _ rfl rfl, evalRes'_rfl, Hom.mapRes'_rfl,
    RingHom.coe_comp, Set.range_comp]
  conv_lhs => rhs; rw [← Set.image_univ]
  rw [Set.image_injective.mpr a.evalRes.injective |>.eq_iff, Set.range_eq_univ]

lemma range_eval_pt (f : X ⟶ Y) [SurjectiveOnStalks f] (a : X.pt K) :
    Set.range (f.pt a).eval = Set.range a.eval :=
  (range_eval_pt_eq_iff ..).mpr (f.bijective_mapRes _).surjective

variable {S : Scheme.{u}} {i : X ⟶ Y} {j : X ⟶ Z} {f : Y ⟶ S} {g : Z ⟶ S}

lemma range_eval_subset_pullback (sq : IsPullback i j f g) (k : L →+* K) (a : X.pt K)
    (hi : Set.range (i.pt a).eval ⊆ Set.range k)
    (hj : Set.range (j.pt a).eval ⊆ Set.range k) :
    Set.range a.eval ⊆ Set.range k := by
  obtain ⟨b, hb⟩ := (exists_map_field_iff ..).mpr hi
  obtain ⟨c, hc⟩ := (exists_map_field_iff ..).mpr hj
  have h : f.pt b = g.pt c :=
    map_field_injective k (by beta_reduce; rw [← pt_map, ← pt_map, hb, hc, ← pt_comp, ← pt_comp, sq.w])
  let d : X.pt L := ⟨sq.lift b.hom c.hom (congrArg hom h)⟩
  have hd : i.pt d = b := pt.ext (sq.lift_fst ..)
  have hd' : j.pt d = c := pt.ext (sq.lift_snd ..)
  rw [← hd, ← pt_map] at hb
  rw [← hd', ← pt_map] at hc
  exact (exists_map_field_iff ..).mp ⟨d, pt.ext (sq.hom_ext
    (congrArg hom hb) (congrArg hom hc))⟩

/-- The residue subfield. -/
def evalField (a : X.pt K) : Subfield K := a.evalRes.fieldRange

lemma coe_evalField (a : X.pt K) : (a.evalField : Set K) = Set.range a.eval :=
  (range_eval _).symm

lemma evalField_pt_le (f : X ⟶ Y) (a : X.pt K) :
    (f.pt a).evalField ≤ a.evalField := by
  rw [← SetLike.coe_subset_coe, coe_evalField, coe_evalField]
  exact range_eval_pt_subset ..

lemma evalField_eq_sup (sq : IsPullback i j f g) (a : X.pt K) :
    a.evalField = (i.pt a).evalField ⊔ (j.pt a).evalField := by
  apply le_antisymm _ (sup_le (evalField_pt_le ..) (evalField_pt_le ..))
  let E := (i.pt a).evalField ⊔ (j.pt a).evalField
  have he : Set.range E.subtype = E := Subtype.range_coe
  rw [← SetLike.coe_subset_coe, ← he, coe_evalField]
  apply range_eval_subset_pullback sq
  · rw [he, ← coe_evalField, SetLike.coe_subset_coe]; exact le_sup_left
  · rw [he, ← coe_evalField, SetLike.coe_subset_coe]; exact le_sup_right

@[simp] lemma evalField_ptRes (x : X) : (X.ptRes x).evalField = ⊤ := by
  rw [← SetLike.coe_set_eq, coe_evalField, ← range_evalRes' _ x (support_ptRes _),
    evalRes'_ptRes]
  exact Set.range_id

lemma evalField_map (a : X.pt K) (g : K →+* L) :
    (a.map g).evalField = a.evalField.map g := by
  apply SetLike.coe_injective
  rw [coe_evalField, ← range_evalRes' _ a.support (support_map ..), evalRes'_map _ _ _ rfl,
    RingHom.coe_comp, Set.range_comp]
  rfl

lemma evalField_pt_ptRes (f : X ⟶ Y) (x : X) :
    (f.pt (X.ptRes x)).evalField = (f.mapRes x).fieldRange := by
  rw [f.pt_ptRes, evalField_map, evalField_ptRes]
  exact SetLike.coe_injective (Set.image_univ ..)

lemma sup_fieldRange_mapRes (sq : IsPullback i j f g) (x : X) :
    (i.mapRes x).fieldRange ⊔ (j.mapRes x).fieldRange = ⊤ := by
  rw [← evalField_pt_ptRes, ← evalField_pt_ptRes,
    ← evalField_eq_sup sq, evalField_ptRes]

end pt
end Scheme

open Scheme.pt

namespace Sp

local instance (x : Sp R) : (x.asIdeal : Ideal R).IsPrime := x.isPrime

/-- Standard identification of the stalk. -/
def osEquiv (x : Sp R) : (Sp R).Os x ≃+* Localization.AtPrime x.asIdeal :=
  (Spec.stalkIso (.of R) x).commRingCatIsoToRingEquiv

/-- Standard identification of the residue field. -/
def resEquiv (x : Sp R) : (Sp R).residueField x ≃+* x.asIdeal.ResidueField :=
  (Scheme.Spec.residueFieldIso (.of R) x).commRingCatIsoToRingEquiv

lemma osEquiv_raw (x : Sp R) (r : R) :
    osEquiv x (raw r x) = algebraMap R _ r := by
  apply (osEquiv x).symm.injective
  rw [RingEquiv.symm_apply_apply, raw_eq_germ]
  exact (ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv x) r).symm

lemma osEquiv_ptOs (x : Sp R) (r : R) :
    osEquiv x (((Sp R).ptOs x).toRingHom r) = algebraMap R _ r := by
  rw [← raw_apply, osEquiv_raw]

lemma resEquiv_res (x : Sp R) (r : (Sp R).Os x) :
    resEquiv x ((Sp R).res x r) = IsLocalRing.residue _ (osEquiv x r) := rfl

lemma resEquiv_ptRes (x : Sp R) (r : R) :
    resEquiv x (((Sp R).ptRes x).toRingHom r) = algebraMap R _ r := by
  rw [Scheme.ptRes_def, toRingHom_map, RingHom.comp_apply, resEquiv_res, osEquiv_ptOs]
  rfl

lemma isLocalization_ptOs (x : Sp R) :
    letI := ((Sp R).ptOs x).toRingHom.toAlgebra
    IsLocalization.AtPrime ((Sp R).Os x) (x.asIdeal : Ideal R) := by
  let := ((Sp R).ptOs x).toRingHom.toAlgebra
  let e : (Sp R).Os x ≃ₐ[R] Localization.AtPrime x.asIdeal :=
    { osEquiv x with commutes' := osEquiv_ptOs x }
  exact (IsLocalization.isLocalization_iff_of_algEquiv _ e).mpr inferInstance

lemma support_asIdeal [IsLocalRing A] (a : (Sp R).pt A) :
    a.support.asIdeal = (IsLocalRing.maximalIdeal A).comap a.toRingHom := by
  conv_lhs => rw [← pt_toRingHom a]
  rfl

lemma support_asIdeal_field (a : (Sp R).pt K) :
    a.support.asIdeal = RingHom.ker a.toRingHom := by
  rw [support_asIdeal, IsLocalRing.maximalIdeal_eq_bot]; rfl

lemma ker_ptRes (x : Sp R) :
    RingHom.ker ((Sp R).ptRes x).toRingHom = x.asIdeal := by
  rw [← support_asIdeal_field, support_ptRes]

lemma raw_unit_iff (x : Sp R) (r : R) : IsUnit (raw r x) ↔ r ∉ x.asIdeal := by
  rw [raw_apply]
  conv_rhs => rw [← support_ptOs x, support_asIdeal]
  exact (not_not (a := IsUnit _)).symm

end Sp

namespace Scheme.pt

lemma range_evalOs' (a : X.pt K) (x : X) (h : a.support = x) :
    Set.range (a.evalOs' x h) = Set.range a.eval := by
  rw [← evalRes'_comp_res, RingHom.coe_comp, Set.range_comp, (res_surjective _).range_eq,
    Set.image_univ, range_evalRes']

lemma range_evalOs (a : X.pt K) : Set.range a.evalOs = Set.range a.eval :=
  range_evalOs' a _ rfl

lemma mem_evalField_frac (a : X.pt K) (p : R →+* X.Os a.support) (M : Submonoid R)
    (hp : letI := p.toAlgebra; IsLocalization M (X.Os a.support))
    (k : K) :
    k ∈ a.evalField ↔
      ∃ r s, a.evalOs (p s) ≠ 0 ∧ k = a.evalOs (p r) / a.evalOs (p s) := by
  have he : (a.evalField : Set K) = Set.range a.evalOs := by
    rw [coe_evalField, range_evalOs]
  constructor
  · let := p.toAlgebra
    have : IsLocalization M (X.Os a.support) := hp
    intro hk
    obtain ⟨z, rfl⟩ := he.le hk
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj M z
    have hu : a.evalOs (p s) ≠ 0 := ((IsLocalization.map_units _ s).map a.evalOs).ne_zero
    exact ⟨r, s, hu, (eq_div_iff hu).mpr (by rw [← map_mul]; exact congrArg a.evalOs h)⟩
  · rintro ⟨r, s, -, rfl⟩
    exact a.evalField.div_mem (he.ge ⟨_, rfl⟩) (he.ge ⟨_, rfl⟩)

lemma mem_evalField_affine {U : X.Opens} (hU : IsAffineOpen U)
    (a : X.pt K) (ha : a.support ∈ U) (k : K) :
    k ∈ a.evalField ↔
      ∃ r s : Γ(X, U), a.eval (X.rawOf U s) ≠ 0 ∧
        k = a.eval (X.rawOf U r) / a.eval (X.rawOf U s) := by
  simp only [eval_def, X.rawOf_apply _ ha]
  exact mem_evalField_frac a (X.germOs _ _ ha) _
    (hU.isLocalization_stalk ⟨_, ha⟩) k

lemma evalField_eq_affine {U : X.Opens} (hU : IsAffineOpen U)
    (a : X.pt K) (ha : a.support ∈ U) :
    a.evalField = Subfield.closure (Set.range (a.eval ∘ X.rawOf U)) := by
  refine le_antisymm ?_ (Subfield.closure_le.mpr (by
    rw [coe_evalField]; rintro _ ⟨s, rfl⟩; exact ⟨_, rfl⟩))
  intro k hk
  obtain ⟨r, s, _, rfl⟩ := (mem_evalField_affine hU a ha k).mp hk
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨r, rfl⟩)
    (Subfield.subset_closure ⟨s, rfl⟩)

lemma mem_evalField_sp (a : (Sp R).pt K) (k : K) :
    k ∈ a.evalField ↔
      ∃ r s, a.toRingHom s ≠ 0 ∧ k = a.toRingHom r / a.toRingHom s := by
  simp only [← Sp.eval_raw]
  simp only [eval_def, Sp.raw_apply]
  exact mem_evalField_frac a _ _ (Sp.isLocalization_ptOs _) k

lemma evalField_eq_sp (a : (Sp R).pt K) :
    a.evalField = Subfield.closure (Set.range a.toRingHom) := by
  refine le_antisymm ?_ (Subfield.closure_le.mpr (by
    rw [coe_evalField]
    rintro _ ⟨r, rfl⟩
    exact ⟨_, Sp.eval_raw ..⟩))
  intro k hk
  obtain ⟨r, s, _, rfl⟩ := (mem_evalField_sp a k).mp hk
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨r, rfl⟩)
    (Subfield.subset_closure ⟨s, rfl⟩)

lemma surjective_eval_pt_iff (f : X ⟶ Y) (a : X.pt K) :
    Function.Surjective (f.pt a).eval ↔
      Function.Surjective a.eval ∧ Function.Surjective (f.mapRes a.support) := by
  rw [← Set.range_eq_univ, ← Set.range_eq_univ (f := a.eval),
    ← range_eval_pt_eq_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h, e⟩ ↦ e.trans h⟩
  have e := Set.eq_univ_of_univ_subset (h.ge.trans (range_eval_pt_subset ..))
  exact ⟨e, h.trans e.symm⟩

lemma ext_of_surjective_mapRes (f : X ⟶ Y) {x : X}
    (hf : Function.Surjective (f.mapRes x))
    {a b : X.pt K} (ha : a.support = x) (hb : b.support = x)
    (he : f.pt a = f.pt b) : a = b := by
  have h : (a.evalRes' x ha).comp (f.mapRes x) = (b.evalRes' x hb).comp (f.mapRes x) := by
    apply ptRes_map_injective
    rw [← map_map, ← map_map, ← f.pt_ptRes, ← pt_map, ← pt_map,
      ptRes_map_evalRes', ptRes_map_evalRes', he]
  have e : a.evalRes' x ha = b.evalRes' x hb :=
    RingHom.ext fun r ↦ by obtain ⟨s, rfl⟩ := hf r; exact RingHom.congr_fun h s
  exact (ptRes_map_evalRes' a x ha).symm.trans
    ((congrArg (X.ptRes x).map e).trans (ptRes_map_evalRes' ..))

lemma exists_of_surjective_mapRes (f : X ⟶ Y) {x : X}
    (hf : Function.Surjective (f.mapRes x)) {r : Y.pt K} (hr : r.support = f x) :
    ∃ a : X.pt K, a.support = x ∧ f.pt a = r := by
  let e := RingEquiv.ofBijective _ ⟨(f.mapRes x).injective, hf⟩
  let g := (r.evalRes' _ hr).comp e.symm.toRingHom
  have h : g.comp (f.mapRes x) = r.evalRes' _ hr :=
    RingHom.ext fun s ↦ congrArg _ (e.symm_apply_apply s)
  exact ⟨(X.ptRes _).map g, by rw [support_map, support_ptRes],
    by rw [pt_map, f.pt_ptRes, map_map, h, ptRes_map_evalRes']⟩

lemma ext_of_surjective_eval (f : X ⟶ Y) {r : Y.pt K} (hr : Function.Surjective r.eval)
    {a b : X.pt K} (ha : f.pt a = r) (hb : f.pt b = r) (hx : a.support = b.support) :
    a = b :=
  ext_of_surjective_mapRes f
    ((surjective_eval_pt_iff f a).mp (by rw [ha]; exact hr)).2 rfl hx.symm
    (ha.trans hb.symm)

lemma surjective_eval_id : Function.Surjective (Sp.pt (RingHom.id K)).eval :=
  fun k ↦ ⟨Sp.raw k, by rw [Sp.eval_raw, Sp.toRingHom_pt, RingHom.id_apply]⟩

lemma rational_ext (f : X ⟶ Sp K) {a b : X.pt K}
    (ha : f.pt a = Sp.pt (RingHom.id K)) (hb : f.pt b = Sp.pt (RingHom.id K))
    (hx : a.support = b.support) : a = b :=
  ext_of_surjective_eval f surjective_eval_id ha hb hx

lemma surjective_toRingHom_ptRes (x : Sp K) :
    Function.Surjective ((Sp K).ptRes x).toRingHom := by
  let a := (Sp K).ptRes x
  have ht : a.toRingHom.fieldRange = ⊤ := by
    rw [← evalField_ptRes x]
    change _ = a.evalField
    rw [evalField_eq_sp]
    exact (Subfield.closure_eq a.toRingHom.fieldRange).symm
  exact Set.range_eq_univ.mp (SetLike.coe_set_eq.mpr ht)

/-- Map from an affine base into a residue field. -/
lemma toRingHom_pt_ptRes (f : X ⟶ Sp R) (x : X) :
    (f.pt (X.ptRes x)).toRingHom = (f.mapRes x).comp ((Sp R).ptRes (f x)).toRingHom := by
  rw [f.pt_ptRes, Sp.toRingHom_map]

lemma surjective_res_iff (f : X ⟶ Sp K) (x : X) :
    Function.Surjective (f.pt (X.ptRes x)).toRingHom ↔ Function.Surjective (f.mapRes x) := by
  rw [toRingHom_pt_ptRes]
  exact ⟨fun h k ↦ by obtain ⟨r, hr⟩ := h k; exact ⟨_, hr⟩,
    fun h ↦ h.comp (surjective_toRingHom_ptRes _)⟩

lemma exists_rational_iff (f : X ⟶ Sp K) (x : X) :
    (∃ a : X.pt K, a.support = x ∧ f.pt a = Sp.pt (RingHom.id K)) ↔
      Function.Surjective (f.pt (X.ptRes x)).toRingHom := by
  rw [surjective_res_iff]
  refine ⟨?_, fun h ↦ exists_of_surjective_mapRes f h (Subsingleton.elim ..)⟩
  rintro ⟨a, rfl, ha⟩
  exact ((surjective_eval_pt_iff ..).mp (by rw [ha]; exact surjective_eval_id)).2

lemma evalRes_comp_pt_ptRes (f : X ⟶ Sp R) (a : X.pt K) :
    a.evalRes.comp (f.pt (X.ptRes a.support)).toRingHom = (f.pt a).toRingHom := by
  rw [← Sp.toRingHom_map, ← pt_map, ptRes_map_evalRes]

lemma mapRes_comp_pt_ptRes (i : X ⟶ Y) (f : Y ⟶ Sp R) (x : X) :
    (i.mapRes x).comp (f.pt (Y.ptRes (i x))).toRingHom =
      ((i ≫ f).pt (X.ptRes x)).toRingHom := by
  rw [← Sp.toRingHom_map, ← pt_map, ← i.pt_ptRes, pt_comp]

end Scheme.pt

end AlgebraicGeometry
