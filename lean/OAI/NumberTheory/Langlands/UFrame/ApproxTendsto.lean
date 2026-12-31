module

public import OAI.Analysis.Langlands.Approx
public import OAI.NumberTheory.Langlands.UFrame.OrderedRing
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# Approximate comparisons and convergence
-/

public section
namespace OAI.NumberTheory.Langlands.UFrame
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands

open Filter Topology

variable {I : Type*} (U : UFrame I) {x y : I → ℝ} {a b : ℝ}

lemma infinitesimal_cls_iff :
    Infinitesimal (U.cls x) ↔ Tendsto x U.f (𝓝 0) := by
  rw [infinitesimal_iff]
  constructor
  · intro h
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hp
    obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
    specialize h n
    ultra at h
    filter_upwards [h] with i hi
    rw [Real.dist_eq, sub_zero]
    by_contra! le
    exact (not_lt_of_ge (((div_lt_iff₀ hp).mp hn).le.trans
      (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n)))) hi
  · intro h n
    have t := h.abs.const_mul (n : ℝ)
    rw [abs_zero,mul_zero] at t
    ultra
    exact t.eventually (gt_mem_nhds zero_lt_one)

lemma near_cls_iff :
    U.cls x ≈ₙ U.cls y ↔ Tendsto (fun i => x i - y i) U.f (𝓝 0) := by
  rw [NearEq,U.cls_sub,U.infinitesimal_cls_iff]

lemma near_std_iff :
    U.cls x ≈ₙ U.std a ↔ Tendsto x U.f (𝓝 a) := by
  change U.cls x ≈ₙ U.cls (fun _ => a) ↔ _
  rw [U.near_cls_iff]
  constructor
  · intro h
    simpa using h.add_const a
  · intro h
    simpa using h.sub_const a

lemma nearLE_cls_iff :
    U.cls x ≦ₙ U.cls y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, x i < y i + ε := by
  have eq : max (U.cls x - U.cls y) 0 = U.cls (fun i => max (x i - y i) 0) := by
    ultra with i
    rfl
  rw [NearLE,eq,U.infinitesimal_cls_iff,Metric.tendsto_nhds]
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ (0:ℝ)), max_lt_iff]
  simp +contextual only [sub_lt_iff_lt_add', and_true]

lemma le_of_nearLE (hx : Tendsto x U.f (𝓝 a)) (hy : Tendsto y U.f (𝓝 b))
    (h : U.cls x ≦ₙ U.cls y) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hp =>
    le_of_tendsto_of_tendsto hx (hy.add_const ε)
      ((U.nearLE_cls_iff.mp h ε hp).mono (fun _ hi => hi.le))

lemma tendsto_limUnder_of_Icc (h : ∀ᶠ i in U.f, x i ∈ Set.Icc a b) :
    Tendsto x U.f (𝓝 (limUnder U.f x)) := by
  apply tendsto_nhds_limUnder
  have hc : (U.ultra.map x : Filter ℝ) ≤ 𝓟 (Set.Icc a b) := le_principal_iff.mpr h
  obtain ⟨l, -, hl⟩ := isCompact_Icc.ultrafilter_le_nhds _ hc
  exact ⟨l, hl⟩

end OAI.NumberTheory.Langlands.UFrame
