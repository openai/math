module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sectors
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Site
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

open Tensor Tensor.Flat PeriodRelations.Score Presentation
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

/-- Gaussian call with volatility |σ| at strike s. -/
def gaussianCall (σ s : ℝ) : ℝ :=
  ∫ x : ℝ, max 0 (σ*x-s) ∂gaussianReal 0 1

/-- Switch between two quantum wires sharing a hub.
Slot order hub, first cloud, second cloud: a basis tells also
which branch is used (at each cloud). -/
def switchTensor (X : Type) : X × Option X × Option X → ℂ := fun z =>
  if z.2 = (some z.1, none) ∨ z.2 = (none, some z.1) then 1 else 0

/-- Place a wire switch: hub on the horizontal axis; physical
cloud coordinates t,u. -/
def switchLayout (X : Type) (side : Side) (h t u : ℝ) :
    Layout Plane (X × Option X × Option X) :=
  (Layout.atom (side.hub h) X).prod
    ((Layout.atom (wall t) _).prod (Layout.atom (wall u) _))

def switchScore {X : Type} (s : ℝ) : X × Option X × Option X → ℝ :=
  fun z => if z.2.2.isSome then -s else 0

def switchCost (v : Profile) (X : Type) (side : Side) (h t u s : ℝ) : ℝ :=
  fee v (switchLayout X side h t u) (switchTensor X) (switchScore s)

/-- MidpointBound tap for one-way shear:
a choice of inserting the identity or inserting one matrix unit
(from i to j). Slot order wire end ('hub'), wire start, tap. -/
def tap {X : Type} (i j : X) : X × X × Bool → ℂ :=
  fun z =>
    if z.2.2 then
      if z.2.1 = i ∧ z.1 = j then 1 else 0
    else
      if z.1 = z.2.1 then 1 else 0

/-- Placement along a horizontal segment, with tap off the midpoint.
Physical y-coordinates t (wire), u (tap). -/
def tapLayout (X : Type) (side : Side) (h t u : ℝ) :
    Layout Plane (X × X × Bool) :=
  (Layout.atom (loc (side.sign*h) t) X).prod
    ((Layout.atom (wall t) _).prod (Layout.atom (loc (side.sign*h/2) u) _))

def tapScore {X : Type} (penalty : ℝ) : X × X × Bool → ℝ :=
  fun z => if z.2.2 then -penalty else 0

/-- B7: Gaussian wire calls in cold prices. -/
def SwitchLimit : Prop :=
  ∀ {ι : Type} {l : Filter ι} {v : ι → Profile},
  (∀ i, (v i).Tight) → (∀ i, Conic (v i)) →
  ∀ (X : ι → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (side : Side) {r t u : ι → ℝ} {c T U : ℝ} (s : ℝ),
    (∀ᶠ i in l, 0 < r i) →
    Tendsto r l (𝓝 0) →
    Tendsto (fun i => (r i)^2 * Real.log (Fintype.card (X i))) l (𝓝 c) →
    Tendsto t l (𝓝 T) →
    Tendsto u l (𝓝 U) →
    Tendsto (fun p : ι × ℝ =>
      switchCost (v p.1) (X p.1) side p.2 (r p.1 * t p.1) (r p.1 * u p.1) s -
      p.2 * Real.log (Fintype.card (X p.1)))
      (l.curry atTop)
      (𝓝 (gaussianCall ((U-T)*Real.sqrt c) s))

/-- F2: exemption for midpoint insertion on a ququart wire. -/
def MidpointBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ {v : Profile}, v.Tight → Conic v →
  ∀ {X : Type} [Fintype X], Fintype.card X = 4 →
  ∀ {i j : X}, i ≠ j →
  ∀ (side : Side) (h t u a : ℝ), 0 < h → 0 ≤ a →
    fee v (tapLayout X side h t u) (tap i j) (tapScore (a * |t-u|)) ≤
      h * Real.log 4 + C * (t-u)^2 / h * Real.exp (-a/C)

lemma switchTensor_ne_zero (X : Type) [Nonempty X] : switchTensor X ≠ 0 := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa [switchTensor] using congrFun h (x, some x, none)

lemma tap_ne_zero {X : Type} (i j : X) : tap i j ≠ 0 := by
  intro h
  simpa [tap] using congrFun h (i,i,false)

lemma isScore_switchTensor (X : Type) (side : Side) (h t u s : ℝ) :
    IsScore (switchLayout X side h t u) (switchScore s) :=
  IsScore.of_at (a := wall u) (fun _ _ hh => congrArg (fun x : Option X => if x.isSome then -s else 0) (hh.2.2 rfl))

lemma isScore_tap (X : Type) (side : Side) (h t u p : ℝ) :
    IsScore (tapLayout X side h t u) (tapScore p) :=
  IsScore.of_at (a := loc (side.sign * h / 2) u)
    (fun _ _ hh => congrArg (fun x : Bool => if x then -p else 0) (hh.2.2 rfl))

section Gaussian

local notation "γ" => gaussianReal 0 1

lemma gint_id : Integrable (fun x => x) γ :=
  (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl

lemma gint_call (σ s : ℝ) :
    Integrable (fun x => max 0 (σ*x-s)) γ :=
  (integrable_const _).sup ((gint_id.const_mul _).sub (integrable_const _))

lemma gaussianCall_nonneg (σ s : ℝ) : 0 ≤ gaussianCall σ s :=
  integral_nonneg (fun _ => le_max_left ..)

@[simp] lemma gaussianCall_neg (σ s : ℝ) :
    gaussianCall (-σ) s = gaussianCall σ s := by
  have h : (γ).map Neg.neg = γ := by rw [gaussianReal_map_neg, neg_zero]
  unfold gaussianCall
  conv_rhs => rw [← h, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_neg, neg_mul]

@[simp] lemma gaussianCall_abs (σ s : ℝ) :
    gaussianCall |σ| s = gaussianCall σ s := by
  cases le_total σ 0 with
  | inl h => simp [abs_of_nonpos h]
  | inr h => simp [abs_of_nonneg h]

lemma gaussianCall_sym (σ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    gaussianCall σ s = ∫ x : ℝ, (max 0 (|σ*x|-s))/2 ∂γ := by
  have e : gaussianCall σ s = (gaussianCall σ s + gaussianCall (-σ) s) / 2 := by rw [gaussianCall_neg]; ring
  rw [e]
  unfold gaussianCall
  rw [← integral_add (gint_call ..) (gint_call ..), ← integral_div]
  congr 1
  ext x
  rw [neg_mul]
  grind [abs_eq_max_neg]

private lemma int_call_right {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun s => max 0 (a-s)) (Ioi 0) ∧
    ∫ s in Ioi 0, max 0 (a-s) = a^2 / 2 := by
  have hd : ∀ s ∈ Ioi (0 : ℝ) \ Ioc 0 a, max 0 (a-s) = 0 := by
    intro s hs
    simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc] at hs
    exact max_eq_left (by grind)
  refine ⟨?_, ?_⟩
  · exact IntegrableOn.of_forall_sdiff_eq_zero
      ((show Continuous (fun s => max 0 (a-s)) by fun_prop).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) measurableSet_Ioi hd
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self hd]
    rw [setIntegral_congr_fun measurableSet_Ioc
      (show EqOn (fun s => max 0 (a-s)) (fun s => a-s) (Ioc 0 a)
        from fun _ hs => max_eq_right (sub_nonneg.mpr hs.2))]
    rw [← intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_sub, integral_id, intervalIntegral.integral_const]
    · simp; ring
    · exact intervalIntegrable_const
    · exact continuous_id.intervalIntegrable ..

private lemma gaussianCall_both (σ : ℝ) :
    IntegrableOn (gaussianCall σ) (Ioi 0) ∧ ∫ s in Ioi 0, gaussianCall σ s = σ^2 / 4 := by
  let f := fun x s => max 0 (|σ*x|-s) / 2
  have ff (x) : ∫ s in Ioi 0, f x s = (σ^2 * x^2) / 4 := by
    unfold f
    rw [integral_div, (int_call_right (abs_nonneg _)).2, sq_abs]
    ring
  have fe : gaussianCall σ =ᵐ[volume.restrict (Ioi 0)] (fun s => ∫ x, f x s ∂γ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using gaussianCall_sym _ (le_of_lt hs)
  have hi : Integrable (Function.uncurry f) ((γ).prod (volume.restrict (Ioi 0))) := by
    apply (integrable_prod_iff (by unfold Function.uncurry f; fun_prop)).mpr
    refine ⟨ae_of_all _ (fun x => (int_call_right (abs_nonneg (σ*x))).1.integrable.div_const 2), ?_⟩
    have h (x s) : ‖f x s‖ = f x s := Real.norm_of_nonneg (div_nonneg (le_max_left ..) (by norm_num))
    simp_rw [Function.uncurry_apply_pair, h, ff]
    exact (((memLp_id_gaussianReal' 2 (by simp)).integrable_sq).const_mul _).div_const _
  refine ⟨hi.integral_prod_right.congr fe.symm, ?_⟩
  rw [integral_congr_ae fe, ← integral_integral_swap hi]
  simp_rw [ff]
  rw [integral_div, integral_const_mul]
  have gs : ∫ x : ℝ, x^2 ∂γ = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal]
      using (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  rw [gs, mul_one]

lemma integrableOn_gaussianCall (σ : ℝ) : IntegrableOn (gaussianCall σ) (Ioi 0) :=
  (gaussianCall_both σ).1

lemma integral_gaussianCall (σ : ℝ) : ∫ s in Ioi 0, gaussianCall σ s = σ^2 / 4 :=
  (gaussianCall_both σ).2

lemma gaussianCall_le_exp (σ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    gaussianCall σ s ≤ |σ| * Real.exp (-s / |σ|) := by
  rw [← gaussianCall_abs]
  generalize hb : |σ| = b
  obtain rfl | hb' : b = 0 ∨ 0 < b := (hb ▸ abs_nonneg σ : 0 ≤ b).eq_or_lt.imp Eq.symm id
  · simp [gaussianCall,hs]
  let c := -s / b - 1
  have hm : ∫ x, Real.exp (1*x) ∂γ = Real.exp (1/2) := by
    change mgf id γ 1 = _
    rw [mgf_id_gaussianReal]
    simp
  calc
    _ ≤ ∫ x, b * Real.exp c * Real.exp (1*x) ∂γ := by
      apply integral_mono (gint_call ..) ((integrable_exp_mul_gaussianReal _).const_mul _)
      intro x
      dsimp only
      rw [one_mul, mul_assoc, ← Real.exp_add]
      refine max_le (by positivity) ?_
      convert mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c + x)) hb'.le using 1
      unfold c
      field_simp
      ring
    _ = b * Real.exp (c + 1/2) := by rw [integral_const_mul, hm, mul_assoc, Real.exp_add]
    _ ≤ _ := by gcongr; unfold c; linarith

end Gaussian

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost
