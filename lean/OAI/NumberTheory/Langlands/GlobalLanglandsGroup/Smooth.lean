module

public import OAI.NumberTheory.Langlands.Frob
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
public import OAI.NumberTheory.Langlands.DegreeOne

/-! Smooth-window detection interface. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

open _root_.Filter Topology
open scoped ContDiff

/-- Smoothed prime sum. -/
def primeSum (f : ℝ → ℂ) (a : FinPlace F → ℂ) (t : ℝ) : ℂ :=
  ∑' v, ((Real.log v.q : ℂ) / v.q * f (Real.log v.q - t)) * a v

variable {f : ℝ → ℂ}

lemma prime_summable (hf : HasCompactSupport f) (a : FinPlace F → ℂ) (t : ℝ) :
    Summable (fun v => ((Real.log v.q : ℂ) / v.q * f (Real.log v.q - t)) * a v) := by
  have hq : Tendsto (fun v : FinPlace F => Real.log v.q - t) cofinite atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp FinPlace.tendsto_q_cofinite))
  apply summable_of_hasFiniteSupport
  apply eventually_cofinite.mp
  filter_upwards [(hq.mono_right atTop_le_cocompact).eventually hf.isCompact.compl_mem_cocompact] with v hv
  simp [image_eq_zero_of_notMem_tsupport hv]

lemma primeSum_add (hf : HasCompactSupport f) (a b : FinPlace F → ℂ) (t : ℝ) :
    primeSum f (fun v ↦ a v + b v) t = primeSum f a t + primeSum f b t := by
  simp only [primeSum, mul_add]
  exact (prime_summable hf a t).tsum_add (prime_summable hf b t)

lemma primeSum_sum {J : Type*} (hf : HasCompactSupport f) (s : Finset J)
    (a : J → FinPlace F → ℂ) (t : ℝ) :
    primeSum f (fun v ↦ ∑ i ∈ s, a i v) t = ∑ i ∈ s, primeSum f (a i) t := by
  simp only [primeSum, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun i _ ↦ prime_summable hf (a i) t

lemma primeSum_const_mul (f : ℝ → ℂ) (c : ℂ) (a : FinPlace F → ℂ) (t : ℝ) :
    primeSum f (fun v ↦ c * a v) t = c * primeSum f a t := by
  simp only [primeSum, ← tsum_mul_left]
  exact tsum_congr fun v ↦ mul_left_comm _ _ _

variable [HasLoc K]

/-- Simultaneous detection of trivial multiplicity on a smooth window. -/
class LocSmoothSM1 : Prop where
  exists_window {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {S : Set (URep.Class (ZF K ι))} (hS : S.Finite) :
      ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        ∀ x ∈ S, Tendsto (primeSum f (fun v ↦ x.char (aFrob K ι v))) atTop
          (𝓝 (URep.Class.homDim 1 x : ℂ))

variable {K ι} [LocSmoothSM1 K]

lemma LocSmoothSM1.test {J : Type*} [Fintype J] (x : J → URep.Class (ZF K ι)) (c : J → ℂ)
    (h : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (primeSum f (fun v ↦ ∑ j, c j * (x j).char (aFrob K ι v))) atTop (𝓝 0)) :
    ∑ j, c j * (URep.Class.homDim 1 (x j) : ℂ) = 0 := by
  obtain ⟨f, hf, hc, hw⟩ := exists_window (Set.finite_range x)
  refine tendsto_nhds_unique ?_ (h f hf hc)
  refine (tendsto_finsetSum _ (fun j _ ↦ (hw _ (Set.mem_range_self j)).const_mul (c j))).congr
    fun t ↦ ?_
  simp_rw [primeSum_sum hc, primeSum_const_mul]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
