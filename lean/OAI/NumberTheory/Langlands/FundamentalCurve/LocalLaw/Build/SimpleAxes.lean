module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Simplex

/-!
# Axis splitting of the cost simplex
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]

namespace Vec
open Classical
variable (z : Vec I) (i : I)

def other (x : I → ℝ) := ∑ j ∈ Finset.univ.erase i, z j * x j

theorem other_mono : Monotone (z.other i) :=
  fun _ _ h => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (z.pos j).le

theorem other_meas : Measurable (z.other i) :=
  (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).measurable

theorem other_nonpos {x} (hx : x ≤ 0) : z.other i x ≤ 0 := by
  simpa [other] using z.other_mono i hx

theorem plus_other (x) : z.linear x = z i*x i + z.other i x :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm

theorem linear_set (a h x) :
    (z.set i a h).linear x = a*x i + z.other i x := by
  rw [plus_other _ i,set_eq]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [z.agree i a h _ (Finset.mem_erase.mp hj).1]

end Vec

namespace Simplex

variable {F : Family D} (S : Simplex F I)

abbrev U := S.cost S.z

theorem U_val (t) : (S.U.cut t).val = S.total (min t S.T) := by
  change S.total t ⊓ S.total S.T = _
  rcases le_total t S.T with h|h
  · rw [min_eq_left h,inf_eq_left.mpr (S.mono h)]
  · rw [min_eq_right h,inf_eq_right.mpr (S.mono h)]

theorem U_top {t} (ht : S.T ≤ t) : S.U.cut t = ⊤ :=
  RankIcc.ext (by rw [S.U_val,min_eq_right ht]; rfl)

theorem U_bot {t} (ht : t < 0) : S.U.cut t = ⊥ :=
  RankIcc.ext (by rw [S.U_val,total,F.cost_bot _ _ ((min_le_left ..).trans_lt ht)]; rfl)

theorem legal_bot : Legal ⊥ S.test := by
  rw [← S.U_bot (by norm_num : (-1:ℝ) < 0)]
  exact S.legal _ _

variable (i : I)

def X : Flag S.G where
  score := S.cube.score (fun x => x i) (measurable_pi_apply i) (fun _ _ h => h i)
  bounded := by
    refine ⟨-S.w i,0,?_⟩
    apply ((S.cube.realizes_score _ _ _).inRange_iff _ _).mpr
    exact S.ae_mem.mono fun _ hx => ⟨hx.1 i,hx.2 i⟩

def Y : Flag S.G where
  score := S.cube.score _ (S.z.other_meas i) (S.z.other_mono i)
  bounded := by
    refine ⟨S.z.other i (-S.w.val), 0, ?_⟩
    apply ((S.cube.realizes_score _ _ _).inRange_iff _ _).mpr
    exact S.ae_mem.mono fun _ hx => ⟨S.z.other_mono i hx.1,S.z.other_nonpos i hx.2⟩

theorem X_on : S.cube.Realizes (S.X i).score (fun x => x i) :=
  S.cube.realizes_score _ (measurable_pi_apply i) (fun _ _ h => h i)

theorem Y_on : S.cube.Realizes (S.Y i).score (S.z.other i) :=
  S.cube.realizes_score _ (S.z.other_meas i) (S.z.other_mono i)

theorem X_val (c) : ((S.X i).cut c).val = S.box.axis i c ⊓ S.space := rfl

theorem X_bot {c} (h : c ≤ 0) : (S.X i).cut c = ⊥ :=
  RankIcc.ext (by rw [X_val,Box.axis_bot _ _ h,bot_inf_eq]; rfl)

theorem Y_le (t) {s} (h : t < s) :
    ∃ r, Agree r S.z i ∧ (S.Y i).cut t ≤ (S.cost r).cut s := by
  let a := (s-t)/S.w i
  have p : 0 < a := div_pos (sub_pos.mpr h) (S.w.pos _)
  refine ⟨S.z.set i a p,S.z.agree _ _ _,cut_le S.cube
    (.ge (S.z.other_meas i) (S.z.other_mono i) (-t)) ((S.z.set i a p).upper s) ?_⟩
  filter_upwards [S.ae_mem] with x hx
  rw [Vec.linear_set]
  have e : a*S.w i = s-t := div_mul_cancel₀ _ (S.w.pos _).ne'
  intro k
  linarith only [e,k,mul_le_mul_of_nonneg_left (show -S.w i ≤ x i from hx.1 i) p.le]

variable (xi : S.z i = 1)
include xi

theorem total_axis {t c} (h : t ≤ c) : S.total t ≤ S.box.axis i c := by
  apply cut_le _ (S.z.upper t) (Box.upper_axis i c)
  filter_upwards [S.box.ae_mem] with x hx
  change -t ≤ S.z.linear x → -c ≤ x i
  rw [Vec.plus_other _ i,xi]
  intro k
  linarith only [k,h,S.z.other_nonpos i hx.2]

theorem X_top {c} (h : S.T ≤ c) : (S.X i).cut c = ⊤ :=
  RankIcc.ext (by rw [X_val, inf_eq_right.mpr (S.total_axis i xi h)]; rfl)

/-- Erasing an axis prefix translates simplex cost. -/
theorem X_rank {c} (h : 0 ≤ c) :
    rk ((S.X i).cut c) + rk (S.U.cut (S.T-c)) = S.G.vol := by
  rcases lt_or_ge S.T c with k|k
  · rw [S.X_top i xi k.le, S.U_bot (by linarith), rk_bot, add_zero]; rfl
  rw [rk_ideal,X_val,rk_ideal (S.U.cut _),S.U_val,min_eq_left (sub_le_self _ h),S.vol_eq]
  have e := S.cap i
  rw [xi,one_mul] at e
  have p : 0 < S.w i - c := by linarith [S.pos]
  let E := F.erosion (S.w.agree i _ p) c (S.w i) h le_rfl (S.w.set_eq ..)
  let R := F.erosion (S.w.agree i _ p) 0 (S.w i - c) le_rfl (sub_le_self _ h) (by simp)
  have a := congrArg rk (F.lift_cut E S.z S.T)
  have b := congrArg rk (F.lift_cut R S.z (S.T-c))
  rw [E.rk_lift,xi,one_mul,Box.axis_width,inf_top_eq] at a
  rw [R.rk_lift,mul_zero,sub_zero,Box.axis_zero,rk_bot,add_zero,sup_bot_eq] at b
  rw [← total,inf_eq_left.mpr (S.total_axis i xi (by linarith [S.pos]))] at b
  rw [b,sup_comm] at a
  linarith! only [a,rk_sup_add_rk_inf (S.box.axis i c) S.space]

end Simplex
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
