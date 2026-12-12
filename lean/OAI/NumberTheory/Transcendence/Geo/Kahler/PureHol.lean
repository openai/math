module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FilteredComparison
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormResolution
public import OAI.NumberTheory.Transcendence.Geo.Kahler.PureWeight
public import OAI.NumberTheory.Transcendence.Geo.Kahler.Purity

/-!
# Purity with holomorphic Hodge filtration
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Function Form CxSh.Log

namespace Kahler

variable (X : Type) [TopologicalSpace X] [Plots X]

lemma realizesFil (p : ℤ) : KForm.RealizesFil (cxFil X p).ι p where
  inj _ := Subtype.val_injective
  range x := ⟨by rintro ⟨y,rfl⟩; exact y.2, fun h => ⟨⟨x,h⟩,rfl⟩⟩

section

variable [CManifold X] [FilteredComparison]

/-- Identification of Hodge-filtered cohomology, from global smooth forms
to hypercohomology of the holomorphic complex (forward direction may
be used without global topological assumptions on X). -/
def filCompare (p i : ℤ) :
    (cxFil X p).cx.H i →+ CutH (holDiff X).cdga.cx i p :=
  (AddEquiv.ofBijective _ ((FilteredComparison.fil X p).rg i)).symm.toAddMonoidHom.comp
    ((intoFil X p).H i)

lemma filCompare_bijective [ParacompactSpace X] [T2Space X] (p i : ℤ) :
    Bijective (filCompare X p i) :=
  (AddEquiv.ofBijective _ ((FilteredComparison.fil X p).rg i)).symm.bijective.comp
    (intoFil_qiso_of_paracompact X p i)

lemma filCompare_commutes (p i : ℤ) (x) :
    (shOfHol X).cxHom.rg.H i (((holDiff X).cdga.cx.cut p).ι.rg.H i
        (filCompare X p i x)) =
      (into X).H i ((cxFil X p).ι.H i x) := by
  have eq : ((shOfHol X).cxHom.rg).comp
      (((holDiff X).cdga.cx.cut p).ι.rg) =
      (shFil X p).ι.rg.comp (shOfHolFil X p).rg := by
    rw [← CxSh.Hom.rg_comp, ← CxSh.Hom.rg_comp, shOfHolFil_ι]
  have h : (shOfHolFil X p).rg.H i (filCompare X p i x) = (intoFil X p).H i x :=
    (AddEquiv.ofBijective _ ((FilteredComparison.fil X p).rg i)).apply_symm_apply _
  have r := Cx.Hom.congr_H eq (filCompare X p i x)
  simp only [Cx.Hom.comp_H,AddMonoidHom.comp_apply,h] at r
  rw [r]
  simpa only [Cx.Hom.comp_H,AddMonoidHom.comp_apply] using
    Cx.Hom.congr_H (into_fil X p) x

end

lemma isHLE [CManifold X] : (sh X).cx.IsHLE 0 := by
  intro x i hi
  have := Cx.single.subsingleton (A := ℂ) hi.ne'
  exact @Surjective.subsingleton ((Cx.single 0 ℂ).H i) _ _ _ (shConst_qiso X x i).2

lemma shBar_into (i : ℤ) (x) :
    shBar.cxHom.rg.H i ((into X).H i x) =
      (into X).H i (barCx.H i x) := by
  rw [← CxSh.Hom.rg_arrow]
  have h := Cx.Hom.congr_H (into_bar X) x
  rw [Cx.Hom.comp_H,Cx.Hom.comp_H] at h
  exact h

theorem pure_hol [CManifold X] [CompactSpace X] [T2Space X] [FilteredComparison]
    (τ : KForm X) :
    Pure 0 (shOfHol X).cxHom shBar.cxHom where
  qi := FilteredComparison.full X
  ge := sh_isGE X
  le := isHLE X
  bijective i p q hpq := by
    rw [← Bijective.of_comp_iff _
      ((filCompare_bijective X p i).prodMap (filCompare_bijective X q i))]
    rw [zero_add] at hpq
    refine Eq.mpr (congrArg Bijective ?_)
      ((into_qiso_of_paracompact X i).comp
        (τ.purity (realizesFil X p) (realizesFil X q) hpq))
    funext ⟨x,y⟩
    simp only [comp_apply,pieces,Prod.map_apply,filCompare_commutes,shBar_into,map_add]

end Kahler

namespace Form

variable {X : Type} [TopologicalSpace X] [Plots X]
variable {x : X} {m : ℤ}

def residueClass (x : X) (m : ℤ) :
    ℂ →+ (((sh X).cx.shift (-m)).stalk x).H m :=
  (Cx.shift.HEquiv _ (add_neg_cancel m)).symm.toAddMonoidHom.comp
    ((((shConst X).single.app x).H 0).comp (Cx.single.HEquiv _ _).symm.toAddMonoidHom)

lemma residueClass_bijective [CManifold X] (x : X) (m : ℤ) : Bijective (residueClass x m) :=
  (Cx.shift.HEquiv _ (add_neg_cancel m)).symm.bijective.comp
    ((shConst_qiso X x 0).comp (Cx.single.HEquiv _ _).symm.bijective)

private abbrev cst (x : X) (z : ℂ) :=
  ((shConst X).single.app x).f 0 (Cx.single.mk 0 z)

private lemma residueClass_eq (x : X) (m : ℤ) (z) :
    residueClass x m z =
      (Cx.shift.HEquiv _ (add_neg_cancel m)).symm (((sh X).cx.stalk x).cl (cst x z)) := by
  simp only [residueClass, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    cst]
  rw [Cx.single.HEquiv_symm_apply, Cx.Hom.H_cl _ (Cx.single.cycle _)]

lemma bar_residueClass (x : X) (m r : ℤ) (z) :
    (((r • shBar.cxHom).shift (-m)).app x).H m (residueClass x m z) =
      residueClass x m (r • starRingEnd ℂ z) := by
  apply (Cx.shift.HEquiv _ (add_neg_cancel m)).injective
  rw [residueClass_eq,residueClass_eq]
  change (Cx.shift.HEquiv _ _) ((((r • shBar.cxHom).app x).shift (-m)).H m _) = _
  rw [Cx.Hom.HEquiv_shift, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
    Cx.Hom.H_cl _ ((Cx.single.cycle _).map ((shConst X).single.app x)),
    CxSh.Hom.zsmul_app, Pi.smul_apply, Cx.Hom.zsmul_f, AddMonoidHom.smul_apply]
  have hc : (shBar.cxHom.app x).f 0 (cst x z) = cst x (starRingEnd ℂ z) :=
    CDGA.e_ext (congrArg (fun t => t.val.val) (shBar_const.app x z))
  rw [hc, cst, cst, ← map_zsmul, ← map_zsmul]

abbrev holValue (x : X) (z : ℂ) : (holDiff X).cdga.stalk x :=
  ((DiffSh.hol_over (holLog X)).constMap.app x z).val.val

private lemma val_reindex {A : CDGA} {i j : ℤ} (h : i = j) (a) :
    (A.cx.reindex h a).val = a.val := by subst j; rfl

lemma residueClass_of_hol {a : ((((holDiff X).cdga.cx).shift (-m)).stalk x).E m}
    (ha : Cx.Cycle _ a)
    (z : ℂ) (hz : (Cx.shift.val a).val = holValue x z) :
    ((((shOfHol X).cxHom).shift (-m)).app x).H m (Cx.cl _ a) =
      residueClass x m z := by
  apply (Cx.shift.HEquiv _ (add_neg_cancel m)).injective
  rw [Cx.Hom.H_cl _ ha, residueClass_eq, AddEquiv.apply_symm_apply]
  refine (Cx.shift.HEquiv_cl _ (ha.map _)).trans ?_
  rw [Cx.reindexH_cl]
  apply congrArg
  apply CDGA.e_ext
  refine (val_reindex _ _).trans ?_
  change ((shOfHol X).app x).f (Cx.shift.val a).val = _
  rw [hz]
  exact congrArg (fun t => t.val.val) ((shOfHol_const X).app x z)

end Form

end OAI.NumberTheory.Transcendence.Analytic
