module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.Basic
public import OAI.NumberTheory.Transcendence.Geo.PD.Line
import OAI.NumberTheory.Transcendence.Geo.An.Eval


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals

/-- Projective line over qbar. -/
abbrev P1 : SchFT qbar := SFT.pline (Sp qbar)

namespace P1

theorem good : MixedTate.IsCompactCurve P1 where
  smooth := by infer_instance
  dim := SFT.rdim_pline
  conn := SFT.pline_pathConnected MixedTate.qfiber
  projective := by infer_instance

abbrev curve : Curve := ⟨P1, good⟩

abbrev C := curve.C
abbrev P := curve.P

/-! ## Chart parametrizations -/

variable {i j : Fin 2}
open ProjectiveLine (mkPt)

section
variable {A : Type} [CommRing A] (s : (Sp qbar).pt A)

def mk (i : Fin 2) (z : A) : P1.pt s :=
  ⟨mkPt i s z, ProjectiveLine.π_pt_mkPt ..⟩

lemma mk_injective (i : Fin 2) : Function.Injective (mk s i) := by
  intro a b h
  exact ((ProjectiveLine.mkPt_inj i s s a b).mp (congrArg Subtype.val h)).2

lemma mk_eq_iff (h : i ≠ j) (a b : A) :
    mk s i a = mk s j b ↔ a * b = 1 := by
  rw [Subtype.ext_iff]
  exact (ProjectiveLine.mkPt_eq_iff h s s a b).trans (and_iff_right rfl)

lemma mk_eq_pt (i : Fin 2) (a : A) :
    mk s i a = (SFT.plineChart qbar i).pt ((A1.ptEquiv s).symm a) := by
  symm
  apply Subtype.ext
  apply Scheme.pt.ext
  let x := (A1.ptEquiv s).symm a
  change x.1.hom ≫ ProjectiveLine.ofPoly qbar i = _
  rw [ProjectiveLine.comp_ofPoly]
  change ProjectiveLine.mk i (A1.lift _ _ ≫ (A1 qbar).π)
    ((A1.lift _ _).appTop (A1.coord qbar)) = _
  rw [A1.lift_π, A1.lift_coord]
  rfl

lemma ratMap_mk (i : Fin 2) (z : qbar) :
    P1.ratMap s (mk _ i z) = mk s i (s.toRingHom z) := by
  apply Subtype.ext
  change (mkPt i _ z).map s.toRingHom = mkPt i s _
  rw [ProjectiveLine.mkPt_map]
  congr 1
  simp

lemma exists_mk [IsLocalRing A] (p : P1.pt s) : ∃ i a, p = mk s i a := by
  rcases p with ⟨p, hp⟩
  obtain ⟨i,t,a,rfl⟩ := ProjectiveLine.exists_mkPt p
  have e : t = s := (ProjectiveLine.π_pt_mkPt ..).symm.trans hp
  subst t
  exact ⟨i, a, rfl⟩

end

section

variable {K : Type} [Field K] (s : (Sp qbar).pt K)

lemma mk_ne_zero (h : i ≠ j) (z : K) :
    mk s i z ≠ mk s j 0 := by
  rw [Ne, mk_eq_iff s h, mul_zero]
  exact zero_ne_one

lemma mk_inv (h : i ≠ j) {z : K} (hz : z ≠ 0) :
    mk s i z⁻¹ = mk s j z :=
  (mk_eq_iff s h ..).mpr (inv_mul_cancel₀ hz)

lemma mem_range_mk_iff (h : i ≠ j) (p : P1.pt s) :
    p ∈ Set.range (mk s i) ↔ p ≠ mk s j 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    exact mk_ne_zero s h z
  · intro hp
    obtain ⟨k,z,rfl⟩ := exists_mk s p
    rcases show k = i ∨ k = j by omega with rfl|rfl
    · exact ⟨z, rfl⟩
    · have hz : z ≠ 0 := by rintro rfl; exact hp rfl
      exact ⟨_, mk_inv s h hz⟩

end

abbrev aff : qbar → P := mk _ 0

def pt0 : P := aff 0

def ptInfty : P := mk _ 1 0

lemma aff_ne_ptInfty (z : qbar) : aff z ≠ ptInfty := mk_ne_zero _ zero_ne_one z

lemma mem_range_aff_iff (p : P) : p ∈ Set.range aff ↔ p ≠ ptInfty :=
  mem_range_mk_iff _ zero_ne_one _

abbrev affC : ℂ → C := mk _ 0

abbrev infty : C := mk _ 1 0

@[simp] lemma atC_aff (z : qbar) : curve.atC (aff z) = affC z := by
  change P1.ratMap MixedTate.qfiber (mk _ _ _) = _
  rw [ratMap_mk, Sp.toRingHom_pt]
  rfl

@[simp] lemma atC_ptInfty : curve.atC ptInfty = infty := by
  change P1.ratMap MixedTate.qfiber (mk _ _ _) = _
  rw [ratMap_mk, map_zero]

lemma affC_ne_infty (z : ℂ) : affC z ≠ infty := mk_ne_zero _ zero_ne_one z

lemma mem_range_affC_iff (p : C) : p ∈ Set.range affC ↔ p ≠ infty :=
  mem_range_mk_iff _ zero_ne_one _

lemma aff_injective : Function.Injective aff := mk_injective _ _

lemma affC_injective : Function.Injective affC := mk_injective _ _

/-! ## Holomorphic charts -/

open Analytic Topology Filter
local notation "s" => MixedTate.qfiber

lemma isOpenEmbedding_mk (i : Fin 2) :
    IsOpenEmbedding (mk s i) := by
  rw [funext (mk_eq_pt s i)]
  exact ((SFT.plineChart qbar i).isOpenEmbedding_an s).comp
    (A1.anHomeomorph s).symm.isOpenEmbedding

lemma holAt_mk (i : Fin 2) (z : ℂ) :
    HolAt (mk s i) z := by
  rw [funext (mk_eq_pt s i)]
  let f := SFT.plineChart qbar i
  exact (f.hom.regAt_an f.over _).comp (A1.regAt_ptEquiv_symm s z)

/-- Chart coordinate; outside chart, value unspecified. -/
def coord (i : Fin 2) : C → ℂ :=
  Function.invFun (mk s i)

@[simp] lemma coord_mk (i : Fin 2) (z : ℂ) : coord i (mk s i z) = z :=
  Function.leftInverse_invFun (mk_injective _ _) _

lemma mk_coord {p : C} (hp : p ∈ Set.range (mk s i)) :
    mk s i (coord i p) = p := by
  rcases hp with ⟨z,rfl⟩
  rw [coord_mk]

lemma holAt_coord {p : C} (hp : p ∈ Set.range (mk s i)) :
    HolAt (coord i) p := by
  let g := (A1.ptEquiv s).symm ∘ coord i
  have hg : HolAt g p := by
    let f := SFT.plineChart qbar i
    apply (f.hom.regAt_an_comp_iff f.over).mp
    change HolAt (fun q => (SFT.plineChart qbar i).pt ((A1.ptEquiv s).symm (coord i q))) p
    refine regAt_id.congr ?_
    filter_upwards [(isOpenEmbedding_mk i).isOpen_range.mem_nhds hp] with q hq
    rw [← mk_eq_pt, mk_coord hq]
  refine ((A1.regAt_ptEquiv (g p)).comp hg).congr (.of_forall fun q => ?_)
  exact (A1.ptEquiv s).apply_symm_apply _

lemma isOpenEmbedding_affC : IsOpenEmbedding affC := isOpenEmbedding_mk _

lemma holAt_affC (z : ℂ) : HolAt affC z := holAt_mk _ z

lemma affC_coord {p : C} (hp : p ≠ infty) :
    affC (coord 0 p) = p :=
  mk_coord ((mem_range_affC_iff _).mpr hp)

lemma holAt_coord0 {p : C} (hp : p ≠ infty) : HolAt (coord 0) p :=
  holAt_coord ((mem_range_affC_iff _).mpr hp)

end P1
end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals
