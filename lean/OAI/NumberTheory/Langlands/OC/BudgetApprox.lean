module

public import OAI.NumberTheory.Langlands.OC.BudgetBasic
public import OAI.NumberTheory.Langlands.PlacesBoxBound
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Approximation with budgets

The adelic approximation used in Paper 1 Lemma `amb:local-lift` (and SP §5.8).
Via a single box estimate, also used to produce a scalar in any budget of
nonnegative degree. Assuming the box estimate here.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

namespace Divisor

open Langlands

variable {s : Scale} {F : LField} {m n : Divisor s F} {d e : Raw s F}


variable [AdeleBoxBound]

/-- Enlarge at infinity to make the underlying boxes rich.
Enlargement does not change the limiting divisor. -/
lemma Rep.rich (hd : Rep m d) (hm : 0 ≤ m.deg) :
    ∃ e, Rep m e ∧ (∀ i (v : FinPlace F), e i v = d i v) ∧
      ∀ᶠ i in s.U, BoxRich (fun v ↦ e i v * s.K i) := by
  classical
  obtain ⟨C,hC⟩ := AdeleBoxBound.bound F
  let w : NumberField.InfinitePlace F := Classical.ofNonempty
  let v := w.toPlace
  let extra (i : s.ι) := max (C / s.K i - total (d i)) 0
  have hx : Tendsto extra s.U (𝓝 0) := by
    have h := ((s.grows_cast_K.const_div_atTop C).sub hd.deg).max
      (tendsto_const_nhds (x := (0 : ℝ)))
    rw [max_eq_right (sub_nonpos.mpr hm)] at h
    exact h
  let bump : Raw s F := fun i ↦ singleRaw s v (extra i / v.weight) i
  have hz : ∀ i u, u ≠ v → bump i u = 0 :=
    fun i u ↦ singleRaw_there v s _ i u
  have hv (i) : bump i v = extra i / v.weight := singleRaw_here v s _ i
  have hr (i) : Raster (s.K i) (bump i) := raster_singleRaw ..
  have hb : Rep 0 bump := by
    rw [← single_zero s v]
    refine rep_at v (.of_forall hr) ?_ (.of_forall hz)
    simpa only [hv,zero_div] using hx.div_const v.weight
  have he : Rep m (d+bump) := by simpa only [add_zero] using hd.add hb
  refine ⟨_,he,fun i u ↦ ?_,?_⟩
  · rw [Pi.add_apply, Pi.add_apply, hz i u.toPlace (by change Place.finite u ≠ Place.infinite w; simp), add_zero]
  filter_upwards [hd.valid.raster,he.valid.raster] with i rd re
  refine hC _ (re.finite.subset ?_) re.values ?_
  · intro u hu h
    exact hu (by simp only [h,zero_mul])
  simp only [← mul_assoc, tsum_mul_right]
  rw [← div_le_iff₀ (s.cast_K_pos i)]
  change C / _ ≤ total (d i + bump i)
  rw [total_add rd.finite (hr i).finite, total_at v (hz i), hv,
    mul_div_cancel₀ _ v.weight_pos.ne', ← sub_le_iff_le_add']
  exact le_max_left _ _

/-- A nonzero scalar under the budget; precise representatives
at finite places. -/
lemma Rep.nonzero (hd : Rep m d) (hm : 0 ≤ m.deg) :
    ∃ e, Rep m e ∧ (∀ i (v : FinPlace F), e i v = d i v) ∧
      ∃ x : s.ι → F, (∀ i, x i ≠ 0) ∧ (Mat.scalar x).Fits e := by
  classical
  obtain ⟨e,re,he,hr⟩ := hd.rich hm
  let P i := BoxRich (fun v ↦ e i v * s.K i)
  let x (i) : F := if h : P i then h.nonzero.choose else 1
  refine ⟨e,re,he,x,fun i ↦ ?_,hr.mono fun i hi v _ _ ↦ ?_⟩
  · dsimp only [x]
    split
    · rename_i h
      exact h.nonzero.choose_spec.1
    · exact one_ne_zero
  · rw [Mat.scalar_apply, show x i = _ from dite_eq_left (show P i from hi)]
    exact hi.nonzero.choose_spec.2 v

lemma exists_scalar (hm : 0 ≤ m.deg) :
    ∃ x : s.ι → F, (∀ i, x i ≠ 0) ∧ (Mat.scalar x).Budget m := by
  obtain ⟨e,re,-,x,hx,h⟩ := m.isRep.nonzero hm
  exact ⟨x,hx,rfl,e,re,h⟩

end Divisor

namespace Mat

open Divisor

variable {s : Scale} {F : LField} {X Y : Space s}
  {m n : Divisor s F} {d e : Raw s F}

/-- Local matrices, globally bounded entrywise by a raw budget. -/
@[expose] def BoxFits (M : ∀ v : Place F, Mat X Y v.Comp) (d : Raw s F) : Prop :=
  ∀ᶠ i in s.U, ∀ v y x, ‖M v i y x‖ ≤ Real.exp (d i v * s.K i)

lemma BoxFits.atMost {M : ∀ v : Place F, Mat X Y v.Comp}
    (h : BoxFits M d) (hd : Rep m d) (v) : (M v).AtMost (m.coeff v) := by
  intro r hr
  filter_upwards [h,(hd.coeff v).eventually (ge_mem_nhds hr)] with i hi hr y x
  exact (hi v y x).trans <| Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)

variable [AdeleBoxBound]

lemma approx (M : ∀ v : Place F, Mat X Y v.Comp)
    (h : ∀ᶠ i in s.U, ∀ᶠ v in cofinite, ∀ y x, ‖M v i y x‖ ≤ 1)
    (hd : Rep m d) (hm : 0 ≤ m.deg) :
    ∃ (N : Mat X Y F) (e : Raw s F), Rep m e ∧ (∀ i (v : FinPlace F), e i v = d i v) ∧
      BoxFits (fun v ↦ N.atPlace v - M v) e := by
  obtain ⟨e,re,he,hr⟩ := hd.rich hm
  let ok i y x (z : F) := ∀ v, ‖algebraMap F _ z - M v i y x‖ ≤ Real.exp (e i v * s.K i)
  let N : Mat X Y F := fun i ↦ Matrix.of fun y x ↦ Classical.epsilon (ok i y x)
  refine ⟨N,e,re,he,?_⟩
  filter_upwards [h,hr] with i hi hr v y x
  have hz : ∃ z, ok i y x z :=
    hr.approx (fun v ↦ M v i y x) (hi.mono fun _ hv ↦ hv y x)
  exact Classical.epsilon_spec hz v

/-- Approximate a finite set of local matrices under a given budget, using a
smaller nonnegative-degree budget to control the error. -/
lemma approx_budget (g : X.grade = Y.grade)
    (S : Finset (Place F)) (M : ∀ v : Place F, Mat X Y v.Comp)
    (hs : ∀ v ∈ S, (M v).AtMost (m.coeff v))
    (hn : 0 ≤ n.deg) (hle : n ≤ m) :
    ∃ N : Mat X Y F, N.Budget m ∧
      ∀ v ∈ S, (N.atPlace v - M v).AtMost (n.coeff v) := by
  classical
  let M' (v) := if v ∈ S then M v else 0
  have h : ∀ᶠ i in s.U, ∀ᶠ v in cofinite, ∀ y x, ‖M' v i y x‖ ≤ 1 := by
    have hz : ∀ᶠ v in cofinite, v ∉ S := by
      simp [eventually_cofinite]
    exact .of_forall fun i ↦ hz.mono fun v hv ↦ by simp [M',hv]
  obtain ⟨N,d,rd,-,he⟩ := approx M' h n.isRep hn
  have hS (v) (hv : v ∈ S) : (N.atPlace v - M v).AtMost (n.coeff v) := by
    simpa only [M', ite_eq_left hv] using he.atMost rd v
  have r := rd.sup m.isRep
  rw [sup_of_le_right hle] at r
  refine ⟨N,budget_of_finite g S r ?_ ?_,hS⟩
  · intro v hv
    have q := ((hS v hv).mono (coeff_mono v hle)).add (hs v hv)
    simpa only [sub_add_cancel] using q
  · filter_upwards [he] with i hi v hv y x
    have q := hi v y x
    simp only [M', ite_eq_right hv, sub_zero, norm_atPlace] at q
    exact q.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_max_left ..) (Nat.cast_nonneg _)))

/-- Arbitrary error bounds at a finite set of places simultaneously. -/
lemma approx_finite (g : X.grade = Y.grade)
    (S : Finset (Place F)) (M : ∀ v : Place F, Mat X Y v.Comp)
    (a b : Place F → ℝ) (hs : ∀ v ∈ S, (M v).AtMost (a v)) :
    ∃ (N : Mat X Y F) (m : Divisor s F), N.Budget m ∧
      ∀ v ∈ S, m.coeff v = a v ∧ (N.atPlace v - M v).AtMost (b v) := by
  obtain ⟨w,hw⟩ := Infinite.exists_notMem_finset S
  let base (c : Place F → ℝ) := ∑ v ∈ S, single s v (c v)
  let bump := single s w (-(base (a ⊓ b)).deg / w.weight)
  have hc (c) (v) (hv : v ∈ S) : (base c + bump).coeff v = c v := by
    have h : v ≠ w := by rintro rfl; contradiction
    rw [coeff_add, coeff_sum_single s v S c hv, coeff_single_ne _ h, add_zero]
  have h1 (v) (hv : v ∈ S) : (M v).AtMost ((base a + bump).coeff v) := by
    rw [hc _ _ hv]
    exact hs v hv
  have h2 : 0 ≤ (base (a ⊓ b) + bump).deg := by
    rw [deg_add,deg_single,mul_div_cancel₀ _ w.weight_pos.ne',add_neg_cancel]
  have h3 : base (a ⊓ b) + bump ≤ base a + bump :=
    add_le_add (Finset.sum_le_sum fun v _ ↦ (single_le_single v).mpr inf_le_left) le_rfl
  obtain ⟨N,hN,he⟩ := approx_budget g S M h1 h2 h3
  exact ⟨N,_,hN,fun v hv ↦ ⟨hc _ _ hv,(he v hv).mono (by rw [hc _ _ hv]; exact inf_le_right)⟩⟩

lemma approx_one (g : X.grade = Y.grade)
    (v : Place F) {M : Mat X Y v.Comp} {a : ℝ} (h : M.AtMost a) (b : ℝ) :
    ∃ (N : Mat X Y F) (m : Divisor s F), N.Budget m ∧
      m.coeff v = a ∧ (N.atPlace v - M).AtMost b := by
  classical
  let M' : ∀ v : Place F, Mat X Y v.Comp := Pi.single v M
  have he : M' v = M := Pi.single_eq_same _ _
  simpa only [Finset.mem_singleton,forall_eq,he] using
    approx_finite g {v} M' (fun _ ↦ a) (fun _ ↦ b)
      (by simpa only [Finset.mem_singleton,forall_eq,he])

end Mat

end OAI.NumberTheory.Langlands.OC
