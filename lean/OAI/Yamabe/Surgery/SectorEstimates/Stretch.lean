module

public import OAI.Yamabe.Surgery.SectorEstimates.SectorChart
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.ProductModel

namespace OAI

/-!
# Parametrizing a witness box by the unit cube
-/

noncomputable section

namespace Yamabe.Surgery.SectorEstimates
open Manifolds Set

local notation "QSpace" => Fin 4 → ℝ
local notation "Q" => Icc (0 : Fin 4 → ℝ) 1

@[expose] public def stretch (w y : ℝ) (x : QSpace) : CornerCoord :=
  ((2*w*x 0, x 1), (y/2 + (3*y/2)*x 2, x 3))

section Box
variable {w y : ℝ} (hw : 0 < w) (hy : 0 < y)

private lemma in_interior {x : QSpace} (hx : x ∈ interior Q) (i : Fin 4) :
    x i ∈ Ioo (0:ℝ) 1 := by
  rw [← pi_univ_Icc, interior_pi_set finite_univ] at hx
  simpa using hx i (mem_univ i)

include hw hy

public lemma stretch_mem {x : QSpace} (hx : x ∈ Q) :
    stretch w y x ∈ box w y := by
  have h (i : Fin 4) : 0 ≤ x i ∧ x i ≤ 1 := ⟨hx.1 i,hx.2 i⟩
  simp only [stretch, box, mem_ofPred, mem_Icc]
  constructor
  · constructor <;> nlinarith [h 0]
  · constructor <;> nlinarith [h 2]

public lemma stretch_pos {x : QSpace} (hx : x ∈ interior Q) :
    0 < (stretch w y x).1.1 ∧ 0 < (stretch w y x).2.1 := by
  have hx0 := (in_interior hx 0).1
  have hx2 := (in_interior hx 2).1
  dsimp only [stretch]
  constructor <;> positivity

private def rep (p : UnitAddCircle) : ℝ := (AddCircle.equivIco (1:ℝ) 0 p).1

private def unstretch (w y : ℝ) (p : CornerCoord) : QSpace :=
  ![p.1.1 / (2*w), rep p.1.2, (p.2.1 - y/2)/(3*y/2), rep p.2.2]

private lemma leftInverse {x : QSpace} (hx : x ∈ interior Q) :
    unstretch w y (stretch w y x) = x := by
  have hr (i : Fin 4) : rep (x i) = x i :=
    AddCircle.equivIco_coe_of_mem ⟨(in_interior hx i).1.le, by simpa using (in_interior hx i).2⟩
  funext i
  fin_cases i <;> simp [unstretch, stretch, hr] <;> field_simp

public lemma stretch_injective : InjOn (stretch w y) (interior Q) := by
  intro x hx x' hx' he
  rw [← leftInverse hw hy hx, he, leftInverse hw hy hx']

public lemma stretch_image : stretch w y '' Q = box w y := by
  refine Subset.antisymm (image_subset_iff.mpr (fun _ ↦ stretch_mem hw hy)) ?_
  intro p hp
  have hr (a : UnitAddCircle) : rep a ∈ Icc (0:ℝ) 1 := by
    apply Ico_subset_Icc_self
    simpa [rep] using (AddCircle.equivIco (1:ℝ) 0 a).2
  refine ⟨unstretch w y p, ?_, ?_⟩
  · rw [← pi_univ_Icc]
    intro i _
    fin_cases i
    · exact ⟨div_nonneg hp.1.1 (by positivity), (div_le_one (by positivity)).mpr hp.1.2⟩
    · exact hr _
    · change (p.2.1 - y/2)/(3*y/2) ∈ Icc (0:ℝ) 1
      exact ⟨div_nonneg (sub_nonneg.mpr hp.2.1) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith [hp.2.2])⟩
    · exact hr _
  · refine Prod.ext (Prod.ext ?_ AddCircle.coe_equivIco)
      (Prod.ext ?_ AddCircle.coe_equivIco)
    all_goals simp [stretch, unstretch]
    all_goals field_simp
    ring

end Box

private lemma half_jet (L M : (QSpace) →L[ℝ] ℝ) (a : ℝ) (x : QSpace) :
    let f := fun z ↦ (a + L z, (M z : UnitAddCircle))
    SmoothAt 1 f x ∧ diff f x = L.prod M := by
  have h1 : SmoothAt 1 (fun z ↦ a + L z) x := SmoothAt.of_contDiff (contDiff_const.add L.contDiff)
  have hm : SmoothAt 1 M x := SmoothAt.of_contDiff M.contDiff
  have hc : SmoothAt 1 (fun t : ℝ ↦ (t : UnitAddCircle)) (M x) := smooth_coe_circle.smoothAt
  refine ⟨h1.prodMk (hc.comp hm), ?_⟩
  refine (diff_prodMk h1 (hc.comp hm)).trans ?_
  rw [diff_comp hc hm, diff_coe_circle, diff_selfModel, diff_selfModel,
    (L.hasFDerivAt.const_add a).fderiv, M.hasFDerivAt.fderiv]
  rfl

variable (w y : ℝ)

private lemma stretch_jet (x : QSpace) :
    SmoothAt 1 (stretch w y) x ∧
      ∀ v, diff (stretch w y) x v =
        ((2*w*v 0,v 1), ((3*y/2)*v 2, v 3)) := by
  let P (i : Fin 4) : (QSpace) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h1 := half_jet ((2*w) • P 0) (P 1) 0 x
  simp only [zero_add] at h1
  obtain ⟨h2,e2⟩ := half_jet ((3*y/2) • P 2) (P 3) (y/2) x
  refine ⟨h1.1.prodMk h2, fun v ↦ ?_⟩
  have he := diff_prodMk h1.1 h2
  rw [h1.2, e2] at he
  exact DFunLike.congr_fun he v

public lemma smoothAt_stretch (x : QSpace) : SmoothAt 1 (stretch w y) x :=
  (stretch_jet w y x).1

public lemma diff_stretch (x v : QSpace) :
    diff (stretch w y) x v = ((2*w*v 0,v 1), ((3*y/2)*v 2, v 3)) :=
  (stretch_jet w y x).2 v

public lemma stretch_columns (x : QSpace) :
    (fun i ↦ diff (stretch w y) x (Pi.single i 1)) =
      ![(((2*w,0),(0,0))), ((0,1),(0,0)),
        ((0,0),(3*y/2,0)), ((0,0),(0,1))] := by
  funext i
  rw [diff_stretch]
  fin_cases i <;> simp

end Yamabe.Surgery.SectorEstimates

end

end OAI
