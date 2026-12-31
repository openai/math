module

public import OAI.NumberTheory.Langlands.LocalSB
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import OAI.NumberTheory.Langlands.UltraSB
import OAI.NumberTheory.Langlands.IsLocalSB.SB

/-!
# Induction for nonarchimedean Schwartz–Bruhat functions
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped SchwartzMap NNReal ENNReal

namespace OAI.NumberTheory.Langlands

namespace IsLocalSB

variable {ι : Type*} [Fintype ι]

section

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [TotallyDisconnectedSpace G] [LocallyCompactSpace G]

/-- To prove a linear property, suffice characteristic functions of cosets of arbitrarily
small compact open subgroups. -/
theorem induction_coset {P : (G → ℂ) → Prop}
    (zero : P 0)
    (add : ∀ f g, P f → P g → P (f + g))
    (smul : ∀ (c : ℂ) f, P f → P (c • f))
    (coset : ∀ s ∈ 𝓝 (0 : G), ∃ H : AddSubgroup G, (H : Set G) ⊆ s ∧
      IsOpen (H : Set G) ∧ ∀ y, P (fun x => (H : Set G).indicator 1 (x - y)))
    {f : G → ℂ} (hf : IsLocalSB f) : P f := by
  have hlc : IsLocallyConstant (fun z => fun x => f (x + z)) :=
    hf.lc_family (a := fun z x => x + z) (continuous_snd.add continuous_fst)
      (b := fun z y => y - z) (continuous_snd.sub continuous_fst)
      (fun z x => add_sub_cancel_right x z)
  obtain ⟨H, hp, ho, hH⟩ := coset _ (IsLocallyConstant.iff_eventually_eq _ |>.mp hlc 0)
  classical
  have := QuotientAddGroup.discreteTopology_iff.mpr ho
  let q : G → G ⧸ H := QuotientAddGroup.mk
  have fs : (q '' tsupport f).Finite :=
    (hf.compactSupport.image QuotientAddGroup.continuous_mk).finite_of_discrete
  let t (a : G ⧸ H) := fun x => (H : Set G).indicator (1 : G → ℂ) (x - a.out)
  have e : f = ∑ a ∈ fs.toFinset, f a.out • t a := by
    funext x
    have hx (a : G ⧸ H) :
        (f a.out • t a) x = if q x = a then f x else 0 := by
      have he : x - a.out ∈ H ↔ q x = a := by
        rw [← QuotientAddGroup.eq_iff_sub_mem, show ((a.out : G) : G ⧸ H) = a from
          Quotient.out_eq' a]
      split_ifs with ha
      · have h := congrFun (hp (he.mpr ha)) a.out
        rw [add_sub_cancel, add_zero] at h
        simp [t, he.mpr ha, h]
      · simp [t, mt he.mp ha]
    rw [Finset.sum_apply]
    simp_rw [hx]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact not_ne_iff.mp (fun hn => h (fs.mem_toFinset.mpr ⟨x, subset_tsupport _ hn, rfl⟩))
  rw [e]
  exact Finset.sum_induction _ P add zero fun a _ => smul _ _ (hH _)

end

variable {G : Type*} [NormedAddCommGroup G] [IsUltrametricDist G]

theorem prod_ultra (g : ι → G → ℂ) (hg : ∀ i, IsLocalSB (g i)) :
    IsLocalSB (fun x : ι → G => ∏ i, g i (x i)) := by
  left
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h (i : ι) : ∀ᶠ y in 𝓝 x, g i (y i) = g i (x i) :=
      ((continuous_apply i).tendsto x).eventually
        ((IsLocallyConstant.iff_eventually_eq _).mp (hg i).lc (x i))
    exact (eventually_all.mpr h).mono fun _ hy => Finset.prod_congr rfl (fun i _ => hy i)
  · refine .of_support_subset_isCompact
      (isCompact_univ_pi (fun i => (hg i).compactSupport)) ?_
    intro x hx i _
    exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _))

theorem induction_prod_ultra [ProperSpace G] {P : ((ι → G) → ℂ) → Prop}
    (zero : P 0)
    (add : ∀ f g, P f → P g → P (f + g))
    (smul : ∀ (c : ℂ) f, P f → P (c • f))
    (prod : ∀ g : ι → G → ℂ, (∀ i, IsLocalSB (g i)) → P (fun x => ∏ i, g i (x i)))
    {f} (hf : IsLocalSB f) : P f := by
  classical
  refine induction_coset zero add smul (fun s hs => ?_) hf
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  have : IsUltrametricDist (ι → G) :=
    ⟨fun x y z => (dist_pi_le_iff (dist_nonneg.trans (le_max_left ..))).mpr (fun i =>
      (IsUltrametricDist.dist_triangle_max _ _ _).trans
        (max_le_max (dist_le_pi_dist x y i) (dist_le_pi_dist y z i)))⟩
  let H := IsUltrametricDist.closedBall_openAddSubgroup (ι → G) hr
  refine ⟨H.toAddSubgroup, sub, H.isOpen, fun y => ?_⟩
  let φ : G → ℂ := (Metric.closedBall 0 r).indicator 1
  have hφ : IsLocalSB φ := indicator (IsUltrametricDist.isOpen_closedBall 0 hr.ne')
    (isCompact_closedBall _ _) 1
  have h := prod _ (fun i => hφ.comp_sub (y i))
  refine (congrArg P (funext (fun x => ?_))).mp h
  change (∏ i, φ (x i - y i)) = (Metric.closedBall 0 r).indicator 1 (x - y)
  simp [φ, Set.indicator, Finset.prod_boole, pi_norm_le_iff_of_nonneg hr.le]

end IsLocalSB
end OAI.NumberTheory.Langlands
