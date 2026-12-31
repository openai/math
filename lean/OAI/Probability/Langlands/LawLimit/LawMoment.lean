module

public import OAI.Probability.Langlands.LawLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weak limits and second moments

Moment convergence for couplings, given marginal second moment convergence.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.Probability.Langlands

namespace LawLimit

open BoundedContinuousFunction

variable {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X] {l : Filter ι}
    {μ : ι → Measure X} {ν : Measure X}

variable [OpensMeasurableSpace X]

theorem eventually_lt_integral (h : LawLimit μ l ν)
    {f : X → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (hν : Integrable f ν)
    (hi : ∀ᶠ i in l, Integrable f (μ i))
    {a : ℝ} (ha : a < ∫ x, f x ∂ν) :
    ∀ᶠ i in l, a < ∫ x, f x ∂μ i := by
  let m (n : ℕ) : X →ᵇ ℝ :=
    ofNormedAddCommGroup (fun x => min (f x) n) (hf.min continuous_const) n fun x => by
      rw [Real.norm_of_nonneg (le_min (hn x) (by positivity))]
      exact min_le_right _ _
  have bd (n x) : ‖m n x‖ ≤ f x := by
    rw [Real.norm_of_nonneg (show 0 ≤ m n x from le_min (hn x) (Nat.cast_nonneg _))]
    exact min_le_left _ _
  have lim : Tendsto (fun n => ∫ x, m n x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence f _ hν
      (fun n => .of_forall (bd n)) (.of_forall fun x =>
        tendsto_const_nhds.congr' (tendsto_natCast_atTop_atTop.eventually
          (eventually_ge_atTop (f x)) |>.mono fun n hn => (min_eq_left hn).symm))
    exact fun n => (m n).continuous.aestronglyMeasurable
  obtain ⟨n,hn'⟩ := (lim.eventually (lt_mem_nhds ha)).exists
  filter_upwards [(h.integral (m n)).eventually (lt_mem_nhds hn'), hi] with i hlow hint
  refine lt_of_lt_of_le hlow (integral_mono ?_ hint (fun x => min_le_left _ _))
  exact hint.mono' (m n).continuous.aestronglyMeasurable (.of_forall (bd n))

theorem dominated (h : LawLimit μ l ν)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hb : ∀ x, |f x| ≤ g x) (hν : Integrable g ν) (hi : ∀ᶠ i in l, Integrable g (μ i))
    (ht : Tendsto (fun i => ∫ x, g x ∂μ i) l (𝓝 (∫ x, g x ∂ν))) :
    Tendsto (fun i => ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) := by
  have int {σ : Measure X} (hi : Integrable g σ) : Integrable f σ :=
    hi.mono' hf.aestronglyMeasurable (.of_forall hb)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨b,hb',hb''⟩ := exists_between ha
    filter_upwards [h.eventually_lt_integral (f := fun x => g x + f x) (hg.add hf)
      (fun x => by linarith [(abs_le.mp (hb x)).1])
      (hν.add (int hν)) (hi.mono fun _ h => h.add (int h))
      (show (∫ x, g x ∂ν) + b < _ from (integral_add hν (int hν)).symm ▸
        add_lt_add_right hb'' _),
      (ht.eventually_lt_const (show _ < (∫ x, g x ∂ν) + (b-a) from by linarith)), hi]
      with i hlow hu hi
    rw [integral_add hi (int hi)] at hlow
    linarith
  · intro a ha
    obtain ⟨b,hb',hb''⟩ := exists_between ha
    filter_upwards [h.eventually_lt_integral (f := fun x => g x - f x) (hg.sub hf)
      (fun x => sub_nonneg.mpr (abs_le.mp (hb x)).2)
      (hν.sub (int hν)) (hi.mono fun _ h => h.sub (int h))
      (show (∫ x, g x ∂ν) - b < _ from (integral_sub hν (int hν)).symm ▸
        sub_lt_sub_left hb' _),
      (ht.eventually_lt_const (show _ < (∫ x, g x ∂ν) + (a-b) from by linarith)), hi]
      with i hlow hu hi
    rw [integral_sub hi (int hi)] at hlow
    linarith

variable {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace (X × Y)]
    {ρ : ι → Measure (X × Y)} {σ : Measure (X × Y)}

omit [OpensMeasurableSpace X] in
theorem dominated_fixed (h : LawLimit ρ l σ)
    (he : ∀ᶠ i in l, (ρ i).fst = σ.fst ∧ (ρ i).snd = σ.snd)
    {f : X × Y → ℝ} {a : X → ℝ} {b : Y → ℝ}
    (hf : Continuous f) (ha : Continuous a) (hb : Continuous b)
    (hia : Integrable a σ.fst) (hib : Integrable b σ.snd)
    (hle : ∀ x, |f x| ≤ a x.1 + b x.2) :
    Tendsto (fun i => ∫ x, f x ∂ρ i) l (𝓝 (∫ x, f x ∂σ)) := by
  have aux (τ : Measure (X × Y)) (e : τ.fst = σ.fst ∧ τ.snd = σ.snd) :
      Integrable (fun x => a x.1 + b x.2) τ ∧
      (∫ x, a x.1 + b x.2 ∂τ) = (∫ x, a x ∂σ.fst) + ∫ y, b y ∂σ.snd := by
    rw [← e.1] at hia ⊢
    rw [← e.2] at hib ⊢
    have ia := hia.comp_aemeasurable (μ := τ) measurable_fst.aemeasurable
    have ib := hib.comp_aemeasurable (μ := τ) measurable_snd.aemeasurable
    refine ⟨ia.add ib, (integral_add ia ib).trans (congrArg₂ _ ?_ ?_)⟩
    · exact (integral_map measurable_fst.aemeasurable hia.aestronglyMeasurable).symm
    · exact (integral_map measurable_snd.aemeasurable hib.aestronglyMeasurable).symm
  obtain ⟨hi,eq⟩ := aux σ ⟨rfl,rfl⟩
  refine h.dominated hf (by fun_prop) hle hi (he.mono fun _ e => (aux _ e).1) ?_
  rw [eq]
  exact tendsto_const_nhds.congr' (he.mono fun _ e => (aux _ e).2.symm)

theorem cross_fixed {ρ : ι → Measure (ℝ × ℝ)} {σ : Measure (ℝ × ℝ)}
    (h : LawLimit ρ l σ)
    (he : ∀ᶠ i in l, (ρ i).fst = σ.fst ∧ (ρ i).snd = σ.snd)
    (ha : Integrable (fun x => x^2) σ.fst)
    (hb : Integrable (fun y => y^2) σ.snd) :
    Tendsto (fun i => ∫ x, x.1 * x.2 ∂ρ i) l (𝓝 (∫ x, x.1 * x.2 ∂σ)) := by
  apply h.dominated_fixed he (by fun_prop) (by fun_prop) (by fun_prop) ha hb
  intro x
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x.1 + x.2), sq_nonneg (x.1 - x.2)]

end LawLimit
end OAI.Probability.Langlands
