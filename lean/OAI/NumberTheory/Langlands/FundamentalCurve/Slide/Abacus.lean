module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Linear readings of functions

In the sliding estimates (Paper 2) we manipulate many nested integrals of
continuous functions. For equational reasoning it helps to have readings
which are linear on the entire function space. We use linear extension
freely to that end. No positivity is expected outside continuous functions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open Filter Topology Set

structure Abacus (X : Type*) where
  read : (X → ℝ) → ℝ
  add : ∀ f g, read (fun x => f x + g x) = read f + read g
  mul : ∀ c f, read (fun x => c * f x) = c * read f

namespace Abacus

variable {X : Type*} (L : Abacus X)

instance : CoeFun (Abacus X) (fun _ => (X → ℝ) → ℝ) := ⟨Abacus.read⟩

theorem congr {f g : X → ℝ} (h : ∀ x, f x = g x) : L f = L g := by rw [funext h]

theorem zero : L (fun _ => 0) = 0 := by simpa using L.mul 0 (fun _ => 0)

theorem neg (f) : L (fun x => -f x) = -L f := by simpa using L.mul (-1) f

theorem sub (f g) : L (fun x => f x - g x) = L f - L g := by
  simp only [sub_eq_add_neg, L.add, L.neg]

theorem mul' (c) (f) : L (fun x => f x * c) = L f * c := by
  simp only [mul_comm _ c, L.mul]

theorem div (c) (f) : L (fun x => f x / c) = L f / c := by
  simp only [div_eq_mul_inv, L.mul']

theorem sum {ι : Type*} (s : Finset ι) (f : ι → X → ℝ) :
    L (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | @insert i s h ih => simp [h, L.add, ih]

def scale (c : ℝ) : Abacus X where
  read f := c * L f
  add f g := by rw [L.add, mul_add]
  mul d f := by rw [L.mul, mul_left_comm]

/-- Extend arbitrarily outside the continuous functions. -/
theorem extend [TopologicalSpace X] (T : (X → ℝ) → ℝ)
    (ha : ∀ f g, Continuous f → Continuous g → T (fun x => f x + g x) = T f + T g)
    (hm : ∀ c f, Continuous f → T (fun x => c * f x) = c * T f) :
    ∃ L : Abacus X, ∀ f, Continuous f → L f = T f := by
  let S : Submodule ℝ (X → ℝ) :=
    { carrier := {f | Continuous f}
      zero_mem' := continuous_const
      add_mem' := fun hf hg => Continuous.add hf hg
      smul_mem' := fun c _ hf => continuous_const.mul hf }
  let t : S →ₗ[ℝ] ℝ :=
    { toFun := fun f => T f.val
      map_add' := fun f g => ha _ _ f.property g.property
      map_smul' := fun c f => hm _ _ f.property }
  obtain ⟨l, hl⟩ := t.exists_extend
  exact ⟨⟨l, fun f g => map_add l f g, fun c f => map_smul l c f⟩,
    fun f hf => LinearMap.congr_fun hl ⟨f,hf⟩⟩

end Abacus

open intervalIntegral

theorem prim_ex (b : ℝ) :
    ∃ L : Abacus ℝ, ∀ f, Continuous f → L f = ∫ t in (0:ℝ)..b, f t :=
  Abacus.extend _ (fun _ _ hf hg => integral_add (hf.intervalIntegrable ..)
    (hg.intervalIntegrable ..)) (fun _ _ _ => integral_const_mul ..)

def primitive (b : ℝ) : Abacus ℝ := (prim_ex b).choose

theorem primitive_eq (b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    primitive b f = ∫ t in (0:ℝ)..b, f t := (prim_ex b).choose_spec f hf

/-- Interval integral as an Abacus. -/
def intg (a b : ℝ) : Abacus ℝ where
  read f := primitive b f - primitive a f
  add f g := by rw [Abacus.add, Abacus.add, add_sub_add_comm]
  mul c f := by rw [Abacus.mul, Abacus.mul, ← mul_sub]

variable {a b : ℝ} {f g : ℝ → ℝ}

theorem intg_eq (hf : Continuous f) :
    intg a b f = ∫ t in a..b, f t := by
  unfold intg
  dsimp only
  rw [primitive_eq b hf, primitive_eq a hf, sub_eq_iff_eq_add', integral_add_adjacent_intervals
    (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)]

theorem intg_self (a f) : intg a a f = 0 := sub_self _

theorem intg_chain (a b c f) : intg a b f + intg b c f = intg a c f := by
  unfold intg; dsimp only; ring

theorem intg_symm (a b f) : intg a b f = - intg b a f := (neg_sub ..).symm

theorem intg_const (a b c) : intg a b (fun _ => c) = (b-a)*c := by
  rw [intg_eq continuous_const, integral_const, smul_eq_mul]

theorem intg_mono (h : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x ∈ Icc a b, f x ≤ g x) :
    intg a b f ≤ intg a b g := by
  rw [intg_eq hf, intg_eq hg]
  exact integral_mono_on h (hf.intervalIntegrable ..) (hg.intervalIntegrable ..) hle

theorem intg_congr (h : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x ∈ Icc a b, f x = g x) :
    intg a b f = intg a b g :=
  le_antisymm (intg_mono h hf hg fun x hx => (he x hx).le)
    (intg_mono h hg hf fun x hx => (he x hx).ge)

theorem intg_nonneg (h : a ≤ b) (hf : Continuous f) (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    0 ≤ intg a b f := by
  simpa [Abacus.zero] using intg_mono h continuous_const hf h0

theorem intg_translate (a b) (hf : Continuous f) (c) :
    intg a b (fun x => f (c + x)) = intg (c+a) (c+b) f := by
  rw [intg_eq (by fun_prop), intg_eq hf, integral_comp_add_left]

theorem intg_dilate (a b) (hf : Continuous f) {c : ℝ} (hc : c ≠ 0) :
    intg a b (fun x => f (c*x)) = c⁻¹ * intg (c*a) (c*b) f := by
  rw [intg_eq (by fun_prop), intg_eq hf, integral_comp_mul_left f hc, smul_eq_mul]

theorem intg_reflect (a b) (hf : Continuous f) :
    intg a b (fun x => f (-x)) = intg (-b) (-a) f := by
  simpa [intg_symm (-a) (-b)] using intg_dilate a b hf (c := -1) (by norm_num)

@[fun_prop]
theorem continuous_intg {X : Type*} [TopologicalSpace X]
    {f : X → ℝ → ℝ} {a b : X → ℝ}
    (hf : Continuous fun z : X × ℝ => f z.1 z.2)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => intg (a x) (b x) (f x) := by
  have hfx (x) : Continuous (f x) :=
    hf.comp (continuous_const.prodMk continuous_id)
  simp only [intg, primitive_eq _ (hfx _)]
  exact (continuous_parametric_intervalIntegral_of_continuous hf hb).sub
    (continuous_parametric_intervalIntegral_of_continuous hf ha)

theorem deriv_intg (a b) (hf : Continuous f) :
    HasDerivAt (fun t => intg a t f) (f b) b := by
  simp only [intg_eq hf]
  exact integral_hasDerivAt_right (hf.intervalIntegrable ..)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem deriv_intg_left (a b) (hf : Continuous f) :
    HasDerivAt (fun t => intg t b f) (-f a) a := by
  simp only [intg_symm _ b]; exact (deriv_intg b a hf).neg

theorem intg_deriv (a b) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) :
    intg a b g = f b - f a := by
  rw [intg_eq hg]
  exact integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hg.intervalIntegrable ..)

theorem intg_parts (a b) {f' g' : ℝ → ℝ} (hf' : Continuous f') (hg' : Continuous g')
    (df : ∀ x, HasDerivAt f (f' x) x) (dg : ∀ x, HasDerivAt g (g' x) x) :
    intg a b (fun x => f x * g' x) =
      f b * g b - f a * g a - intg a b (fun x => f' x * g x) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun x => (dg x).continuousAt
  rw [eq_sub_iff_add_eq', ← Abacus.add]
  exact intg_deriv (f := fun x => f x * g x) a b (by fun_prop) fun x => (df x).mul (dg x)

theorem intg_id (a b) : intg a b (fun t => t) = b^2/2 - a^2/2 := by
  refine intg_deriv (f := fun t => t^2/2) a b continuous_id fun x => ?_
  simp only [sq]
  have d := hasDerivAt_id' x
  have e := (d.mul d).div_const 2
  rw [show (1*x + x*1)/2 = x by ring] at e
  exact e

/-- Symmetric interval average. -/
def win (s : ℝ) : Abacus ℝ := (intg (-s) s).scale (2*s)⁻¹

variable {s : ℝ}

theorem win_eq (s f) : win s f = (2*s)⁻¹ * intg (-s) s f := rfl

theorem win_const (hs : 0 < s) (c) : win s (fun _ => c) = c := by
  rw [win_eq, intg_const]
  field_simp; ring

theorem win_id (s) : win s (fun t => t) = 0 := by rw [win_eq, intg_id]; ring

theorem win_mono (hs : 0 < s) (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ t ∈ Icc (-s) s, f t ≤ g t) :
    win s f ≤ win s g :=
  mul_le_mul_of_nonneg_left (intg_mono (by linarith) hf hg hle) (by positivity)

theorem win_deriv (s) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun x => win s (fun t => f (x+t)))
      ((2*s)⁻¹ * (f (x+s)-f (x-s))) x := by
  have h (x : ℝ) : intg (x+-s) (x+s) f = intg 0 (x+s) f - intg 0 (x-s) f :=
    (eq_sub_iff_add_eq').mpr (intg_chain ..)
  have d (y : ℝ) : HasDerivAt (fun x => intg 0 (x+y) f) (f (x+y)) x := by
    simpa only [mul_one] using! (deriv_intg 0 (x+y) hf).comp x ((hasDerivAt_id' x).add_const y)
  simp only [win_eq, intg_translate _ _ hf, h]
  exact ((d s).sub (d (-s))).const_mul _

@[fun_prop]
theorem continuous_win {X : Type*} [TopologicalSpace X]
    {f : X → ℝ → ℝ} (s) (hf : Continuous fun z : X × ℝ => f z.1 z.2) :
    Continuous fun x => win s (f x) := by
  simp only [win_eq]
  fun_prop

/-! ## Parameter dependence -/

section

variable {X : Type*} [TopologicalSpace X]

theorem on_compact {K : Set X} {ι : Type*} {P : ι → X → Prop} {l : Filter ι}
    (hK : IsCompact K) (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, P z.1 z.2) :
    ∀ᶠ i in l, ∀ x ∈ K, P i x := by
  have : ∀ᶠ z in l ×ˢ 𝓝ˢ K, P z.1 z.2 := hK.mem_prod_nhdsSet_of_forall h
  exact this.curry.mono fun _ hi => hi.self_of_nhdsSet

/-- Bounded on continuous functions by a multiple of sup norm on a fixed
compact set. -/
structure Controls (L : Abacus X) (K : Set X) : Prop where
  compact : IsCompact K
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : X → ℝ), Continuous f → ∀ c, 0 ≤ c →
    (∀ x ∈ K, |f x| ≤ c) → |L f| ≤ C*c

namespace Controls

variable {L : Abacus X} {K : Set X} (h : Controls L K)
include h

theorem congr {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x ∈ K, f x = g x) : L f = L g := by
  obtain ⟨C, -, b⟩ := h.bound
  simpa [L.sub, sub_eq_zero] using b _ (show Continuous (fun x => f x - g x) from hf.sub hg)
    0 le_rfl (fun x hx => by simp [he x hx])

theorem tendsto {ι : Type*} {l : Filter ι} {f : ι → X → ℝ} {g : X → ℝ}
    (hf : ∀ᶠ i in l, Continuous (f i)) (hg : Continuous g)
    (ht : ∀ x ∈ K, Tendsto (fun z : ι × X => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    Tendsto (fun i => L (f i)) l (𝓝 (L g)) := by
  obtain ⟨C, hC, b⟩ := h.bound
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := ε / (C+1)
  have hc : 0 < c := by unfold c; positivity
  have : ∀ᶠ i in l, ∀ x ∈ K, |f i x - g x| ≤ c := by
    apply on_compact h.compact
    intro x hx
    exact (((ht x hx).sub (hg.continuousAt.tendsto.comp tendsto_snd)).abs).eventually
      (ge_mem_nhds (by simpa using hc))
  filter_upwards [hf,this] with i hi he
  rw [Real.dist_eq, ← L.sub]
  exact (b _ (hi.sub hg) c hc.le he).trans_lt
    (by linarith [show c * (C+1) = ε from div_mul_cancel₀ _ (by positivity)])

theorem continuous {Y : Type*} [TopologicalSpace Y] {f : Y → X → ℝ}
    (hf : Continuous fun z : Y × X => f z.1 z.2) : Continuous (fun y => L (f y)) := by
  have hi (y) : Continuous (f y) := hf.comp (continuous_const.prodMk continuous_id)
  rw [continuous_iff_continuousAt]
  exact fun y => h.tendsto (Eventually.of_forall hi) (hi y) fun x _ =>
    by rw [← nhds_prod_eq]; exact hf.continuousAt

theorem deriv {f f' : ℝ → X → ℝ} (a : ℝ)
    (hf' : Continuous fun z : ℝ × X => f' z.1 z.2)
    (hd : ∀ t x, HasDerivAt (fun t => f t x) (f' t x) t) :
    HasDerivAt (fun t => L (f t)) (L (f' a)) a := by
  let g (b : ℝ) (x : X) := intg 0 1 (fun t => f' (a+t*(b-a)) x)
  have hg : Continuous fun z : ℝ × X => g z.1 z.2 := by
    unfold g
    refine continuous_intg (hf'.comp (Continuous.prodMk ?_ ?_)) continuous_const continuous_const
    all_goals fun_prop
  have eg : g a = f' a := funext fun x => by simp [g,intg_const]
  have e (b) : L (f b) - L (f a) = L (g b) * (b-a) := by
    rw [← L.sub, ← L.mul']
    refine L.congr fun x => ?_
    unfold g
    rw [← Abacus.mul']
    have d (t : ℝ) : HasDerivAt (fun t => f (a+t*(b-a)) x)
        (f' (a+t*(b-a)) x * (b-a)) t := by
      have u := ((hasDerivAt_id' t).mul_const (b-a)).const_add a
      rw [one_mul] at u
      exact (hd _ _).comp t u
    rw [intg_deriv 0 1 _ d, one_mul, zero_mul, add_zero, add_sub_cancel]
    exact (hf'.comp (Continuous.prodMk (by fun_prop) continuous_const)).mul continuous_const
  rw [hasDerivAt_iff_tendsto_slope, ← eg]
  refine ((h.continuous hg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [slope_def_field,e,mul_div_cancel_right₀ _ (sub_ne_zero.mpr (show b ≠ a from hb))]

theorem swap_intg {f : ℝ → X → ℝ} (a b)
    (hf : Continuous fun z : ℝ × X => f z.1 z.2) :
    intg a b (fun t => L (f t)) = L (fun x => intg a b (fun t => f t x)) := by
  have d t : HasDerivAt (fun s => L (fun x => intg a s (fun u => f u x))) (L (f t)) t :=
    h.deriv t hf fun u x => deriv_intg _ _ (hf.comp (continuous_id.prodMk continuous_const))
  rw [intg_deriv a b (h.continuous hf) d]
  simp only [intg_self, Abacus.zero, sub_zero]

end Controls
end

theorem controls_of_mono {X : Type*} [TopologicalSpace X] {L : Abacus X} {K : Set X}
    (hK : IsCompact K)
    (hm : ∀ f g, Continuous f → Continuous g → (∀ x ∈ K, f x ≤ g x) → L f ≤ L g) :
    Controls L K := by
  let C := L (fun _ => 1)
  refine ⟨hK,C, ?_, ?_⟩
  · rw [← L.zero]; exact hm _ _ continuous_const continuous_const fun _ _ => zero_le_one
  · intro f hf c hc hb
    rw [show C*c = L (fun _ => c) by simpa [C] using (L.mul' c (fun _ => 1)).symm,
      abs_le, ← L.neg]
    exact ⟨hm _ _ continuous_const hf (fun x hx => (abs_le.mp (hb x hx)).1),
      hm _ _ hf continuous_const (fun x hx => (abs_le.mp (hb x hx)).2)⟩

theorem controls_intg (h : a ≤ b) : Controls (intg a b) (Icc a b) :=
  controls_of_mono isCompact_Icc (fun _ _ => intg_mono h)
