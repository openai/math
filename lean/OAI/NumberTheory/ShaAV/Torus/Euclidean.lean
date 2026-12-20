module
public import OAI.NumberTheory.ShaAV.Metric.Aff
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Complex topology on projective varieties

Defined via affine charts. Chordal distance is continuous, and locally
bi-Lipschitz-comparable with sup distance in a chart.
-/

public section
noncomputable section

open Filter Topology TopologicalSpace
open OAI.NumberTheory.RankCircuits.EC

namespace SAV.PV

variable (X : PV)

/-- Usual Euclidean topology on complex points. -/
@[implicit_reducible] def euclidean : TopologicalSpace X :=
  generateFrom {s | ∃ (i : X.ι) (u : Set (X.ι → ℂ)),
    IsOpen u ∧ s = {x | X.coord x i ≠ 0 ∧ X.aff x i ∈ u}}

attribute [local instance] euclidean

variable {x : X} {i : X.ι}

private theorem euclid_basic (i : X.ι) {s : Set (X.ι → ℂ)} (hs : IsOpen s) :
    IsOpen {x : X | X.coord x i ≠ 0 ∧ X.aff x i ∈ s} :=
  isOpen_generateFrom_of_mem ⟨i, s, hs, rfl⟩

theorem euclid_eventually_ne (hx : X.coord x i ≠ 0) :
    ∀ᶠ y in 𝓝 x, X.coord y i ≠ 0 := by
  filter_upwards [(X.euclid_basic i isOpen_univ).mem_nhds (x := x) ⟨hx,trivial⟩] with y hy using hy.1

theorem euclid_aff (hx : X.coord x i ≠ 0) :
    Tendsto (fun y => X.aff y i) (𝓝 x) (𝓝 (X.aff x i)) := by
  refine tendsto_nhds.mpr fun s hs hx' => ?_
  filter_upwards [(X.euclid_basic i hs).mem_nhds (x := x) ⟨hx,hx'⟩] with y hy using hy.2

variable {α : Type*} {l : Filter α}

theorem euclid_of_rep {f : α → X} {c : α → ℂ} {b : ℂ}
    (hb : b ≠ 0)
    (h : Tendsto (fun a => c a • X.coord (f a)) l (𝓝 (b • X.coord x))) :
    Tendsto f l (𝓝 x) := by
  apply tendsto_nhds_generateFrom_iff.mpr
  rintro _ ⟨i,s,hs,rfl⟩ ⟨hi,hx⟩
  replace h (j) : Tendsto (fun a => c a * X.coord (f a) j) l (𝓝 (b * X.coord x j)) :=
    tendsto_pi_nhds.mp h j
  have hne := (h i).eventually_ne (mul_ne_zero hb hi)
  have ht : Tendsto (fun a => X.aff (f a) i) l (𝓝 (X.aff x i)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    have hj := (h j).div (h i) (mul_ne_zero hb hi)
    rw [mul_div_mul_left _ _ hb] at hj
    refine hj.congr' ?_
    filter_upwards [hne] with a ha using mul_div_mul_left _ _ (mul_ne_zero_iff.mp ha).1
  filter_upwards [hne,ht.eventually (hs.mem_nhds hx)] with a ha ha'
    using ⟨(mul_ne_zero_iff.mp ha).2,ha'⟩

theorem euclid_of_aff {f : α → X} (hx : X.coord x i ≠ 0)
    (h : Tendsto (fun a => X.aff (f a) i) l (𝓝 (X.aff x i))) :
    Tendsto f l (𝓝 x) := by
  simp only [aff_eq_inv_smul] at h
  exact X.euclid_of_rep (inv_ne_zero hx) h

theorem euclidean_le : X.euclidean ≤ X.top := by
  apply le_generateFrom
  rintro s ⟨d,f,hf,rfl⟩
  obtain ⟨P,hP,rfl⟩ := X.mem_forms.mp hf
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change X.ev P x ≠ 0 at hx
  rw [ev_apply] at hx
  have ha : X.aff x (X.lead x) = X.coord x := by simp [aff_eq_inv_smul]
  have ht := (P.continuous_eval.tendsto _).comp
    (X.euclid_aff (show X.coord x (X.lead x) ≠ 0 by simp))
  rw [ha] at ht
  filter_upwards [ht.eventually_ne hx] with y hy
  change P.eval (X.aff y (X.lead x)) ≠ 0 at hy
  rw [aff_eq_inv_smul, hP.eval_smul] at hy
  change X.ev P y ≠ 0
  rw [ev_apply]
  exact (mul_ne_zero_iff.mp hy).2

/-- Compactness via projection from normalized representatives of sup norm 1. -/
theorem euclid_compact : CompactSpace X where
  isCompact_univ := by
    refine isCompact_iff_ultrafilter_le_nhds.mpr fun u _ => ?_
    let r (y : X) := (‖X.coord y‖ : ℂ)⁻¹
    let v (y : X) := r y • X.coord y
    have hv (y : X) : v y ∈ Metric.sphere 0 1 := by
      have : ‖X.coord y‖ ≠ 0 := norm_ne_zero_iff.mpr (X.normalized y).ne_zero
      simp [v, norm_smul, r, this]
    obtain ⟨w, hw, ht⟩ := (isCompact_sphere _ _).ultrafilter_le_nhds (u.map v)
      (le_principal_iff.mpr (show ∀ᶠ y in (u : Filter X), v y ∈ Metric.sphere 0 1 from
        Eventually.of_forall hv))
    change Tendsto v u (𝓝 w) at ht
    have hw' : w ≠ 0 := by rintro rfl; simp at hw
    have cut (d : ℕ) (P : MvPolynomial X.ι ℂ) (hP : P.IsHomogeneous d)
        (hvan : ∀ y, P.eval (X.coord y) = 0) : P.eval w = 0 :=
      (isClosed_eq P.continuous_eval continuous_const).mem_of_tendsto ht
        (Eventually.of_forall fun y => by
          change P.eval (r y • X.coord y) = 0
          rw [hP.eval_smul, hvan, mul_zero])
    obtain ⟨y,c,rfl⟩ := X.cut_smul hw' cut
    have hc : c ≠ 0 := by rintro rfl; simp at hw'
    exact ⟨y, trivial, tendsto_id'.mp (X.euclid_of_rep (c := r) hc ht)⟩

local notation "W" => World.inf 1

theorem euclid_chord : Continuous (fun z : X × X => X.chord W z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro z
  let i := X.lead z.1
  let j := X.lead z.2
  let a (t : X × X) := X.aff t.1 i
  let b (t : X × X) := X.aff t.2 j
  have hi : X.coord z.1 i ≠ 0 := by simp [i]
  have hj : X.coord z.2 j ≠ 0 := by simp [j]
  have ha : ContinuousAt a z := (X.euclid_aff hi).comp continuous_fst.continuousAt
  have hb : ContinuousAt b z := (X.euclid_aff hj).comp continuous_snd.continuousAt
  have hw : ContinuousAt (fun t => (W).wedge (a t) (b t)) z := by
    simp only [World.wedge, World.sup_one_eq_norm]
    apply ContinuousAt.norm
    apply tendsto_pi_nhds.mpr
    intro p
    replace ha := tendsto_pi_nhds.mp ha
    replace hb := tendsto_pi_nhds.mp hb
    exact ((ha p.1).mul (hb p.2)).sub ((ha p.2).mul (hb p.1))
  have hd : ContinuousAt (fun t => (W).sup (a t) * (W).sup (b t)) z := by
    simp only [World.sup_one_eq_norm]
    exact ha.norm.mul hb.norm
  have hd' : (W).sup (a z) * (W).sup (b z) ≠ 0 :=
    mul_ne_zero (zero_lt_one.trans_le (X.one_le_sup_aff W hi)).ne'
      (zero_lt_one.trans_le (X.one_le_sup_aff W hj)).ne'
  refine (hw.div hd hd').congr ?_
  filter_upwards [hd.eventually_ne hd'] with t ht
  exact (div_eq_iff ht).mpr ((X.wedge_aff W _ _ _ _).trans (mul_assoc ..))

theorem euclid_t2 : T2Space X := by
  have he : Set.diagonal X = {z | X.chord W z.1 z.2 = 0} :=
    Set.ext fun _ => (X.chord_eq_zero W).symm
  rw [t2_iff_isClosed_diagonal, he]
  exact isClosed_eq X.euclid_chord continuous_const

open Asymptotics

theorem theta_aff (hx : X.coord x i ≠ 0) {f g : α → X}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 x)) :
    (fun a => X.chord W (f a) (g a)) =Θ[l] (fun a => X.aff (f a) i - X.aff (g a) i) := by
  constructor
  · refine isBigO_iff.mpr ⟨(W).loss 2, ?_⟩
    filter_upwards [hf.eventually (X.euclid_eventually_ne hx)] with a ha
    rw [Real.norm_of_nonneg (X.chord_nonneg ..), ← World.sup_one_eq_norm]
    exact X.chord_le_aff W ha _
  · let B := ‖X.aff x i‖ + 1
    have hb : ∀ᶠ y in 𝓝 x, X.coord y i ≠ 0 ∧ (W).sup (X.aff y i) ≤ B := by
      simp only [World.sup_one_eq_norm]
      exact (X.euclid_eventually_ne hx).and
        ((X.euclid_aff hx).norm.eventually (ge_mem_nhds (lt_add_one _)))
    refine isBigO_iff.mpr ⟨B ^ 2, ?_⟩
    filter_upwards [hf.eventually hb, hg.eventually hb] with a ha ha'
    rw [Real.norm_of_nonneg (X.chord_nonneg ..), ← World.sup_one_eq_norm]
    exact X.aff_sub_le_of_bounds W ha.1 ha'.1 ha.2 ha'.2

end SAV.PV
