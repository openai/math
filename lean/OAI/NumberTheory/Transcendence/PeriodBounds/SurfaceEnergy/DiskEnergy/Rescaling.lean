module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Pullback
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability

/-!
# Single-leg axiom, rescaling

Suppose we can send Dirichlet data to another target, with squared
distances between any datum and any transformed field value multiplied
by a factor r plus an offset independent of that datum. Then fluxes
transform by the same r, so fee differences do too.

Special case: rescaling and isometric image, even giving purity
(since fillings exist independently of purity).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

variable {ι : Type} {P : ι → Port S}
  {X Y : Type*} [MetricSpace X] [WSpace X] [MetricSpace Y] [WSpace Y]

structure Leg (P : ι → Port S) (g : ι → X → Y) (r : ℝ) : Prop where
  sq (i : ι) (x y : X) : dist (g i x) (g i y) ^ 2 = r * dist x y ^ 2
  turn {a : ι → X} {f : S → X} (hf : Filled P a f) :
    ∃ v, Filled P (fun i => g i (a i)) v ∧
      ∀ i z, ∃ c, ∀ x, dist (g i x) (v z) ^ 2 = r * dist x (f z) ^ 2 + c

variable {g : ι → X → Y} {r : ℝ}

theorem leg_of_scale {q : X → Y} (hq : WMap q)
    (hd : ∀ x y, dist (q x) (q y) = r * dist x y) :
    Leg P (fun _ => q) (r^2) where
  sq _ x y := by rw [hd,mul_pow]
  turn hf := ⟨_,hf.map hq, fun _ _ => ⟨0, fun x => by rw [Function.comp_apply, hd, mul_pow, add_zero]⟩⟩

variable [Space X] [Space Y]

theorem Leg.chord (h : Leg P g r) (i : ι) (x y : X) (t : I) :
    g i (CAT.chord x y t) = CAT.chord (g i x) (g i y) t := by
  have := sub_nonneg.mpr t.prop.2
  apply eq_chord
  all_goals
    have ht := t.prop.1
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    rw [h.sq, mul_pow, h.sq]
    simp; exact le_of_eq (by ring)

theorem widen_single [DecidableEq ι] (P : ι → Port S) (i : ι) (t : ℝ) :
    widen P (Pi.single i t) = swell P i t := by
  funext j
  by_cases e : j = i
  · subst j; simp [widen, swell]
  · simp [widen, swell, e]

theorem Legal.swell_near [IsSurface S] [Finite ι] (hp : Legal P) (i : ι) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Legal (swell P i t) := by
  classical
  obtain ⟨w,hw,H⟩ := hp.buffer
  filter_upwards [ge_mem_nhds hw] with t ht
  rw [← widen_single]
  apply H.puff_widen
  intro j
  by_cases e : j = i
  · subst j; simpa using ht
  · simpa [e] using hw.le

variable [IsSurface S] [CompactSpace S] [Finite ι]
  [CompleteSpace X] [DiskSpace X] [CompleteSpace Y] [DiskSpace Y]
  [PureSpace Y] [Nonempty Y] [MeromorphicJets.ImmersionExistence]

theorem Leg.der (h : Leg P g r) (hp : Legal P) {a : ι → X} {f : S → X}
    (hf : Filled P a f) (b : ι → X) :
    HasDerivWithinAt (fun t => fee P (fun i => g i (slide a b t i)))
      (r * -(∑' i, flux f (P i) (a i) (b i))) (Ici 0) 0 := by
  obtain ⟨v,hv,e⟩ := h.turn hf
  have fluxes (i : ι) : flux v (P i) (g i (a i)) (g i (b i)) = r * flux f (P i) (a i) (b i) := by
    have he (z : Circle) : force v (P i) (g i (a i)) (g i (b i)) z =
        r * force f (P i) (a i) (b i) z := by
      apply tendsto_nhds_unique (hv.force_limit hp i (g i (b i)) z)
      refine ((hf.force_limit hp i (b i) z).const_mul r).congr (fun s => ?_)
      obtain ⟨_,hc⟩ := e i ((P i).read s z)
      dsimp only [watch]
      rw [← h.chord, hc, hc, h.sq]
      ring
    simp_rw [flux, he, integral_const_mul]
    ring
  rw [mul_neg, ← tsum_mul_left, ← tsum_congr fluxes]
  simp_rw [slide,h.chord]
  exact (hp.rates Y).value _ _ hv

theorem Leg.base (h : Leg P g r) (hp : Legal P) (x : X) (b : ι → X) :
    fee P (fun i => g i x) ≤ fee P (fun i => g i (b i)) := by
  have k : HasDerivWithinAt (fun t =>
      fee P (slide (fun i => g i x) (fun i => g i (b i)) t)) 0 (Ici 0) 0 := by
    have d := h.der hp (filled_const x) b
    simp_rw [slide, h.chord] at d
    exact (by simpa using d :
      HasDerivWithinAt (fun t => fee P
        (fun i => CAT.chord (g i x) (g i (b i)) (step t))) 0 (Ici 0) 0)
  simpa [slope_def_field] using ((hp.rates Y).convex _ _).le_slope_of_hasDerivWithinAt_Ioi
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_lt_one (k.mono Ioi_subset_Ici_self)

theorem Leg.fee_rate (h : Leg P g r) (hp : Legal P) (hr : r ≠ 0) (x : X) :
    Rate P (fun a =>
      (fee P (fun i => g i (a i)) - fee P (fun i => g i x)) / r) where
  const y := by
    rw [le_antisymm (h.base hp y (fun _ => x)) (h.base hp x (fun _ => y)), sub_self, zero_div]
  value a b _ hf := by
    have k := ((h.der hp hf b).sub_const (fee P (fun i => g i x))).div_const r
    rw [mul_div_cancel_left₀ _ hr] at k
    exact k

theorem Leg.fee_eq (h : Leg P g r) (hp : Legal P) (a : ι → X) (x : X) :
    fee P (fun i => g i (a i)) =
      r * fee P a + fee P (fun i => g i x) := by
  have : Nonempty X := ⟨x⟩
  by_cases hr : r = 0
  · have e (i : ι) : g i (a i) = g i x := by simpa [hr] using h.sq i (a i) x
    rw [funext e, hr, zero_mul, zero_add]
  have e := congrFun ((h.fee_rate hp hr x).eq_fee fun b => ⟨_,hp.filled b⟩) a
  rw [mul_comm]
  exact sub_eq_iff_eq_add.mp ((div_eq_iff hr).mp e)

variable [Nonempty X] {q : X → Y}

theorem fee_scale (hp : Legal P) (hq : WMap q)
    (hd : ∀ x y, dist (q x) (q y) = r * dist x y) (a : ι → X) :
    fee P (q ∘ a) = r ^ 2 * fee P a := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa [Function.comp_def, (hp.rates Y).const] using (leg_of_scale hq hd).fee_eq hp a x

theorem scaled_rate (hp : Legal P) (hq : WMap q) (hr : 0 < r)
    (hd : ∀ x y, dist (q x) (q y) = r * dist x y) :
    Rate P (fee (X := X) P) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := (leg_of_scale hq hd).fee_rate hp (by positivity) x
  rw [← h.eq_fee (fun b => ⟨_,hp.filled b⟩)]
  exact h

theorem scaled_rates (hp : Legal P) (hq : WMap q) (hr : 0 < r)
    (hd : ∀ x y, dist (q x) (q y) = r * dist x y) :
    Rates P (fee (X := X)) where
  toRate := scaled_rate hp hq hr hd
  solve a := ⟨_,hp.filled a⟩
  average a := by
    let b (i : ι) : C(Circle, Y) := ⟨_, hq.continuous.comp (a i).continuous⟩
    have e (z : Circle) : (fun i => b i z) = q ∘ (fun i => a i z) := rfl
    have m : (fun i => wCenter (b i)) = q ∘ (fun i => wCenter (a i)) :=
      funext fun i => (hq.map (a i) (b i) fun _ => rfl).symm
    have h := (hp.rates Y).average b
    simp_rw [m,e,fee_scale hp hq hd, integral_const_mul] at h
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < r ^ 2)).mp h
  radius i a f hf := by
    have h := ((hp.rates Y).radius i _ (hf.map hq)).div_const (r^2)
    have n (z : Circle) :
        speed (q ∘ f) (P i) ((q ∘ a) i) z ^ 2 = r ^ 2 * speed f (P i) (a i) z ^ 2 := by
      rw [← mul_pow]
      congr 1
      apply tendsto_nhds_unique (((hf.map hq).land hp i).speed_limit z)
      simpa only [Function.comp_apply, hd, mul_div_assoc] using
        ((hf.land hp i).speed_limit z).const_mul r
    simp_rw [n, integral_const_mul] at h
    rw [mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hp.swell_near i] with t ht
    rw [fee_scale ht hq hd, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')]
  box a x y hx hy t := by
    let z := (1-(t:ℝ)) • x + (t:ℝ) • y
    have hz : z ≤ 0 := convex_Iic (0 : ι → ℝ) (show x ∈ Iic 0 from hx) (show y ∈ Iic 0 from hy) (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel ..)
    have h :
        fee (widen P z) (q ∘ a) ≤
          (1-(t:ℝ)) * fee (widen P x) (q ∘ a) + t * fee (widen P y) (q ∘ a) :=
      (hp.rates Y).box (q ∘ a) x y hx hy t
    rw [fee_scale (hp.widen_down hx) hq hd, fee_scale (hp.widen_down hy) hq hd,
      fee_scale (hp.widen_down hz) hq hd,
      mul_left_comm (1-(t:ℝ)), mul_left_comm (t:ℝ), ← mul_add] at h
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < r ^ 2)).mp h

theorem Spring.of_prerequisites.{u,v} : Spring.{u,v} where
  pure {X} _ _ _ _ {Y} _ _ _ _ _ _ {f} hf _ hr hd := by
    have := hf.disk fun x y h => dist_eq_zero.mp (by
      apply (mul_eq_zero.mp _).resolve_left hr.ne'
      rw [← hd, h, dist_self])
    constructor
    intro _ S _ _ _ _ ι _ P hp
    have := Nonempty.map f inferInstance
    exact scaled_rates hp hf hr hd
  scale hf _ hd := by intros; exact fee_scale (by assumption) hf hd _

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
