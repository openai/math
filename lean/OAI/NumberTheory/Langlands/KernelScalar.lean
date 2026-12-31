module

public import OAI.NumberTheory.Langlands.Harmonic.Act
public import OAI.NumberTheory.Langlands.Harmonic.UnaryGrade
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Chart.Diagonal
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Graded
public import OAI.NumberTheory.Langlands.Harmonic.Duality
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Trace

/-!
# Scalar chart

Paper 3 §§9,26 in model coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Arena FundamentalCurve.Context HeckeLFunctions.Kernel _root_.CategoryTheory

namespace HeckeLFunctions.Kernel

variable {Z : Type} [Monoid Z]

/-- Leg renaming (including repetition) as an arrow between powers. -/
def relabel {m n : ℕ} (f : Fin n → Fin m) : free Z m ⟶ free Z n :=
  toFree (fun i => coord _ (f i))

abbrev pr {m} (i : Fin m) : free Z m ⟶ free Z 1 := relabel (fun _ => i)
abbrev dd : free Z 1 ⟶ free Z 2 := relabel (fun _ => 0)
abbrev p12 : free Z 3 ⟶ free Z 2 := relabel Fin.castSucc
abbrev p23 : free Z 3 ⟶ free Z 2 := relabel Fin.succ

end HeckeLFunctions.Kernel

namespace Harmonic

open CategoryTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

abbrev legs : Legs H.unary where
  gr d := H.grade d
  i := H.gradeIn
  p := H.gradeOut

lemma presents_legs : H.legs.Presents H.unary.gr where
  low := H.height_unary
  left := H.gradeOut_in
  right := H.gradeIn_out

/-- Integration along middle factor in Künneth coordinates. -/
def overMiddle : H.R 3 →L[ℂ] H.R 2 :=
  both (ContinuousLinearMap.id ℂ H.unary) H.overFirst

open ContinuousLinearMap (compL)


abbrev scalarChart : Chart H.unary H.unary (H.R 2) where
  r := H.legs
  s := H.legs
  box := (tensEquiv _ _).toContinuousLinearEquiv
  pair := (compL ℂ _ _ _ H.q.top).comp H.unary.mul
  diag := H.q.top.comp (H.pullR dd).L
  act := H.squareAct
  cube := (compL ℂ _ _ _ H.overMiddle).comp
    ((H.R 3).mul.bilinearComp (H.pullR p12).L (H.pullR p23).L)

lemma overMiddle_box (x y z : H.unary) :
    H.overMiddle (box x (box y z)) = H.q.top y • box x z := by
  rw [overMiddle, both_box, overFirst_box, map_smul, ContinuousLinearMap.id_apply]

lemma scalar_cross (y x) :
    H.scalarChart.cross y x = H.pullR (pr (0:Fin 2)) y * H.pullR (pr (1:Fin 2)) x := by
  rw [show pr (Z := TimeGroup K) (0:Fin 2) = (coord _ 0).toOne by rfl,
      show pr (Z := TimeGroup K) (1:Fin 2) = (coord _ 1).toOne by rfl,
      pullR_coord, pullR_coord]
  exact (left_right y x).symm

lemma scalar_act (k x) :
    H.scalarChart.act k x = H.overFirst (H.pullR (pr (0:Fin 2)) x * k) := by
  rw [show pr (Z := TimeGroup K) (0:Fin 2) = (coord _ 0).toOne by rfl, pullR_coord]
  exact H.squareAct_apply _ _

lemma dd_box (y x : H.unary) : H.pullR dd (box y x) = y * x := by
  simp only [pullR_box, dd, relabel, toFree_label, leg_coord, z_coord, unaryPull_one,
    leg_single, SHom.id_apply]


private lemma p12_box (x y : H.unary) :
    H.pullR p12 (box x y) = box x (left H.unary H.unary y) := by
  simp only [pullR_box, p12, relabel, toFree_label, leg_coord, z_coord, unaryPull_one,
    SHom.id_apply]
  exact left_right x _

private lemma p23_box (x y : H.unary) :
    H.pullR p23 (box x y) = right H.unary _ (box x y) := by
  simp only [pullR_box, p23, relabel, toFree_label, leg_coord, z_coord, unaryPull_one,
    SHom.id_apply]
  rw [← left_right, map_mul]
  rfl

lemma scalar_cube_box (w x y z : H.unary) :
    H.scalarChart.cube (box w x) (box y z) = H.q.top (x*y) • box w z := by
  change H.overMiddle (H.pullR p12 (box w x) * H.pullR p23 (box y z)) = _
  rw [p12_box, p23_box, box_mul_right, left_mul_box, overMiddle_box]

lemma top_gradeIn (d : Fin 3) (x : H.grade d) (y : H.grade d.rev) :
    H.q.top (H.gradeIn d x * H.gradeIn d.rev y) = H.cupCoeff d x y := by
  fin_cases d
  · change H.q.top (H.unary.unitL x * H.q.last y) = H.cupCoeff 0 x y
    simp [cupCoeff_zero, unitL_apply]
  · change H.q.top (H.q.form x * H.q.form y) = H.cupCoeff 1 x y
    simp [cupCoeff_one, form_mul_form]
  · change H.q.top (H.q.last x * H.unary.unitL y) = H.cupCoeff 2 x y
    simp [cupCoeff_two, unitL_apply, mul_comm (G := ℂ)]

lemma top_unmatched {d e : Fin 3} (hne : d.rev ≠ e)
    {x y} (hx : H.unary.gr.Homog d.val x) (hy : H.unary.gr.Homog e.val y) :
    H.q.top (x*y) = 0 := by
  have h := (H.unary.homog_mul hx hy).proj (2:Fin 3).val
  rw [ite_eq_right, ← H.gradeIn_out] at h
  · change H.gradeOut 2 _ = 0
    rw [← H.gradeOut_in 2 (H.gradeOut 2 (x*y)), h, map_zero]
  · simp only [Ne, Fin.ext_iff, Fin.val_rev] at hne
    omega

lemma top_diag_sign (d : Fin 3) {y x}
    (hy : H.unary.gr.Homog d.rev.val y) (hx : H.unary.gr.Homog d.val x) :
    H.q.top (y*x) = (-1) ^ d.val * H.q.top (x*y) := by
  rw [H.unary.comm hy hx, map_smul, smul_eq_mul]
  congr 1
  fin_cases d <;> norm_num [Hyper.sgn, Fin.val_rev]

private lemma scalar_perfect (d : Fin 3) :
    Function.Bijective (H.scalarChart.pairing d) := by
  obtain ⟨e,h⟩ := (AntiUnit.perfect (H.baseD d) one_ne_zero).2
  have he : ⇑(H.scalarChart.pairing d) = ⇑e := by
    funext y
    apply ContinuousLinearMap.ext
    intro x
    simp only [h, one_mul]
    exact H.top_gradeIn d x y
  rw [he]
  exact e.bijective

lemma scalar_compatible : H.scalarChart.Compatible where
  right := H.presents_legs.split
  left := H.presents_legs.split
  perfect := H.scalar_perfect
  unmatched h x y := H.top_unmatched h (H.homog_gradeIn _ _) (H.homog_gradeIn _ _)
  diagonal d y x := by
    change H.q.top (H.pullR dd (box _ _)) = _
    rw [dd_box]
    exact H.top_diag_sign d (H.homog_gradeIn _ _) (H.homog_gradeIn _ _)
  action := H.squareAct_box
  composition := H.scalar_cube_box

theorem scalar_valid (w) :
    H.scalarChart.Valid w ↔ (H.R 2).gr.Homog 2 w := by
  have h := H.scalarChart.proj_two (q := (H.R 2).gr) H.presents_legs H.presents_legs
    (fun _ _ _ _ hy hx => homog_box hy hx) w
  rw [Chart.Valid, Chart.includeK_coords]
  change H.scalarChart.box (∑ d : Fin 3, PTensor.map (H.legs.proj d.rev) (H.legs.proj d) _) = w ↔ _
  rw [← h]
  exact ⟨fun e => e ▸ (H.R 2).gr.homog_proj 2 w, fun hw => hw.proj_self⟩

/-- Geometric diagonal, kernel trace theorem and cube rule (scalar model). -/
theorem scalar_diagonal : H.scalarChart.Diagonal :=
  H.scalar_compatible.diagonalLaw

end Harmonic
end OAI.NumberTheory.Langlands
