module

public import OAI.NumberTheory.Langlands.GradingGrades
public import OAI.NumberTheory.Langlands.Flow
import OAI.NumberTheory.Langlands.GradeSys.FlatEstimate

/-!
Horizontal crossing: in successive grades `w→v→u` with first long, test pairings
increase through a contraction carrying repeated `v` inputs beneath their first
`u` sublayer. This is an averaging inequality even for non-repeated inputs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

private theorem first_error (S : GradeSys) {w v u : PosReal} {n m : ℕ+}
    (h : WidthEq w v n) (h' : WidthEq v u m)
    (J : S.win v → S.win u) (hJ : ∀ x, J x ≤ S.layer 0 u x) (x : S.win w) :
    let y i := (S.uGrade v n x i).val
    gap ((Shares.uniform n).vec (fun i => (Shares.uniform m).vec (fun _ => J (y i))))
        ((Shares.uniform n).vec (fun i => S.uGrade u m (y i))) ≤
      ((n : ℕ) : ℝ)⁻¹ * S.mass := by
  intro y
  simp only [Shares.gap_power, Shares.vec_val]
  let ε := ((n : ℕ) : ℝ)⁻¹ * S.mass
  have he : (Shares.uniform m).avg (fun _ => ε) = ε := by
    rw [Shares.avg_const, Shares.total_uniform, one_mul]
  rw [Shares.avg_comm]
  refine le_trans ?_ he.le
  refine Shares.avg_mono _ fun (j : Fin m) => ?_

  have hz : Fits v 0 u := by simpa using h'.fits ⟨0, m.pos⟩
  have hj := h'.fits j
  refine le_trans (Shares.avg_mono _ fun i => ?_) (S.drift_uGrade h x hz hj)
  rw [S.val_uGrade]
  refine (gap_mono_left (hJ _) _).trans ?_
  rw [gap, inf_of_le_right (S.layer_anti hz hj hj.1 _)]

namespace GradeSeq

variable {I : Type*} {U : UFrame I}
  {w v u : I → PosReal} (X : GradeSeq U)
  {D : WidthDiv U w v} (E : WidthDiv U v u) (K : WidthDiv U w u)
  {B : Batch U}
  (R : CutSeq.Map ((X.win v).power B) (X.win u))

def BelowFirst : Prop :=
  ∀ᶠ i in U.f, ∀ x, R.micro i ((B.shares i).vec (fun _ => x)) ≤ (X.sys i).layer 0 (u i) x

theorem cross_flag (hd : D.Long) (hR : X.BelowFirst R) (z : (X.win w).Flags) :
    (((X.win u).diagMap E.batch).power D.batch).flag
      ((R.power D.batch).flag
        ((((X.win v).diagMap B).power D.batch).flag (X.grade D z))) =
      ((X.gradeMap E).power D.batch).flag (X.grade D z) := by
  let W := ((X.win u).power E.batch).power D.batch
  refine W.flag_ext fun t => ?_
  rw [CutSeq.Map.ge_flag, CutSeq.Map.ge_flag, CutSeq.Map.ge_flag,
    CutSeq.Map.ge_flag, ge_grade, gradeMono]
  refine eq_of_le_of_rk_ge ?_ ?_
  · obtain ⟨x, hx⟩ := (X.win w).lim_surjective (z.ge t)
    rw [← hx, CutSeq.Map.map_lim, CutSeq.Map.map_lim, CutSeq.Map.map_lim,
      CutSeq.Map.map_lim, CutSeq.Map.map_lim]
    refine W.lim_le_of_error (X.tendsto_inv_mul_mass hd) ?_
    filter_upwards [D.eventually_eq, E.eventually_eq, hR] with i hi hi' hj
    exact first_error (X.sys i) hi hi'
      (fun a => R.micro i ((B.shares i).vec (fun _ => a))) hj (x i)
  · simp only [CutSeq.Map.rk_map, le_refl]

include E in
theorem test_cross (hd : D.Long) (hR : X.BelowFirst R) (z : (X.win w).Flags)
    (y : ((X.win v).power B).Flags) :
    pairing (((X.win v).power D.batch).repeatFlag B (X.grade D z))
        ((((X.win v).diagMap D.batch).power B).flag y) ≤
      X.test K z (R.flag y) := by
  rw [← ((X.win v).swapMap D.batch B).pairing_eq ((X.win v).isHom_swapMap _ _),
    CutSeq.swap_flag_repeat, CutSeq.swap_flag_diag]
  refine ((R.power D.batch).pairing_le _ _).trans ?_
  refine ((((X.win u).diagMap E.batch).power D.batch).pairing_le _ _).trans ?_
  rw [test, ← ((X.win u).splitMap D E K).pairing_eq ((X.win u).isHom_splitMap D E K),
    split_flag_grade, CutSeq.split_flag_repeat, X.cross_flag E R hd hR z,
    CutSeq.Map.power_flag_repeat, CutSeq.Map.power_flag_repeat]
  exact le_rfl

end OAI.NumberTheory.Langlands.GradeSeq

namespace OAI.NumberTheory.Langlands.GradeSeq.Flow

variable {I : Type*} {U : UFrame I}
  {w v u : I → PosReal} {X : GradeSeq U}
  {B : Batch U}
  (F : X.Flow v u B)

open Classical in
def micro (i : I) (x : ((X.win v).power B).L i) : (X.win u).L i :=
  if h : F.good i then (F.atIndex i h).map x else ⊥

theorem micro_eq {i : I} (h : F.good i) (x : ((X.win v).power B).L i) :
    F.micro i x = (F.atIndex i h).map x := by rw [micro, dite_eq_left h]

def cutMap : CutSeq.Map ((X.win v).power B) (X.win u) :=
  .ofExact F.micro
    (F.eventually_good.mono (fun i hi x y h => by
      rw [F.micro_eq hi, F.micro_eq hi]
      exact (F.atIndex i hi).map.monotone h))
    (F.eventually_good.mono (fun i hi x => by
      rw [F.micro_eq hi, RankMono.rk_apply, (F.atIndex i hi).scale, one_mul]))
    (F.eventually_good.mono (fun _ hi => by rw [F.micro_eq hi, RankMono.map_top]))

theorem belowFirst : X.BelowFirst F.cutMap := by
  filter_upwards [F.eventually_good] with i hi x
  exact (F.micro_eq hi _).le.trans ((F.atIndex i hi).const_le x)

def map : RankMono ((X.win v).power B).lat (X.win u).lat := F.cutMap.map

@[simp] theorem map_scale : F.map.scale = 1 := rfl


theorem map_lim {x : ((X.win v).power B).Sec} {y : (X.win u).Sec}
    (h : ∀ᶠ i in U.f, ∀ hi, (F.atIndex i hi).map (x i) = y i) :
    F.map (((X.win v).power B).lim x) = (X.win u).lim y := by
  refine F.cutMap.map_lim_of_eq ?_
  filter_upwards [F.eventually_good, h] with i hi h'
  exact (F.micro_eq hi _).trans (h' hi)

theorem map_lim_approx {x : ((X.win v).power B).Sec} {y : (X.win u).Sec}
    {ε : I → ℝ} (hε : Filter.Tendsto ε U.f (nhds 0))
    (h : ∀ᶠ i in U.f, ∀ hi, rdist ((F.atIndex i hi).map (x i)) (y i) ≤ ε i) :
    F.map (((X.win v).power B).lim x) = (X.win u).lim y := by
  refine F.cutMap.map_lim_approx hε ?_
  filter_upwards [F.eventually_good, h] with i hi h'
  change rdist (F.micro i _) _ ≤ _
  rw [F.micro_eq hi]
  exact h' hi

theorem map_pref (t : ℝ) :
    F.map ((X.win v).repeatHom B ((X.unitDepth v).pref t)) = (X.unitDepth u).pref t := by
  rw [X.pref_lim, X.pref_lim, CutSeq.repeatHom_lim]
  refine F.map_lim (.of_forall fun i hi => ?_)
  rw [mul_comm t, mul_comm t]
  exact (F.atIndex i hi).pref t

def flag : ((X.win v).power B).Flags → (X.win u).Flags :=
  F.cutMap.flag

theorem ge_flag (x : ((X.win v).power B).Flags) (t : ℝ) : (F.flag x).ge t = F.map (x.ge t) := rfl


theorem contraction : ConeContraction F.flag :=
  F.cutMap.contraction

theorem radius (x : ((X.win v).power B).Flags) : dist (F.flag x) 0 = dist x 0 :=
  F.cutMap.radius x

theorem pairing_le (x y : ((X.win v).power B).Flags) :
    pairing x y ≤ pairing (F.flag x) (F.flag y) :=
  F.cutMap.pairing_le x y

theorem flag_vertical : F.flag ((X.win v).repeatFlag B (X.vertical v)) = X.vertical u :=
  (X.win u).flag_ext fun _ => F.map_pref _

end OAI.NumberTheory.Langlands.GradeSeq.Flow
