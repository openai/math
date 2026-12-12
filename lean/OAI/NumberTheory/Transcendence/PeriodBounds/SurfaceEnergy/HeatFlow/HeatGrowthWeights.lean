module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatRadialBarriers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BallEstimates

/-!
# Growth weights
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

variable {k : Kind}

structure GrowthWeight (a : ℝ) (P : k.Plane → ℝ) : Prop where
  pos (x) : 0 < P x
  nn : 0 ≤ a
  continuous : Continuous P
  slide (x y) : P y ≤ P x * (1 + dist x y) ^ a

variable {X : Type*} [MetricSpace X]

def SupportedAction (P : k.Plane → ℝ) (c : ℝ) (f : k.Plane → X) :=
  ∀ x, Pitch f x (c * P x)

namespace SupportedAction
variable {a c : ℝ} {P : k.Plane → ℝ} (w : GrowthWeight a P) {f : k.Plane → X}
  (hf : SupportedAction P c f)

include hf
lemma lip : LocallyLipschitz f := fun x => (hf x).exists_lip

include w

lemma stretch [Keel] (hc : 0 < c) (x y) :
    dist (f x) (f y) ≤ c * P x * (1 + dist x y)^a * dist x y := by
  obtain ⟨g,hg⟩ := Keel.plane_gown k
  let r : Depth k.Plane := ⟨x,c * P x,mul_pos hc (w.pos _),a,w.nn⟩
  have s : r.Span g id f := by
    intro z
    apply ((ConformalMetric.pitch_tension (p := id) (g := g)
      (.of_forall fun _ => (Keel.d_eq hg _ _).symm)).mp (hf z)).mono
    change c * P z ≤ c * P x * (1+g.d x z)^a
    rw [Keel.d_eq hg,mul_assoc]
    exact mul_le_mul_of_nonneg_left (w.slide x z) hc.le
  have : PreconnectedSpace k.Plane := by
    cases k
    · exact (inferInstance : PreconnectedSpace ℂ)
    · exact (inferInstance : PreconnectedSpace UpperHalfPlane)
  simpa [Depth.bound,r,Keel.d_eq hg] using s.dist_le x y

end SupportedAction

variable {a c : ℝ} {P : k.Plane → ℝ} {f : k.Plane → X}

lemma poly_exp {r} (hr : 0 ≤ r) (ha : 0 ≤ a) :
    (1+r)^a ≤ Real.exp (a*r) := by
  have h : 0 < 1+r := by linarith
  rw [Real.rpow_def_of_pos h,Real.exp_le_exp]
  nlinarith [Real.log_le_sub_one_of_pos h]

lemma GrowthWeight.drift (w : GrowthWeight a P) (x y) : P y ≤ P x * Real.exp (a*dist x y) :=
  (w.slide x y).trans (mul_le_mul_of_nonneg_left (poly_exp dist_nonneg w.nn) (w.pos x).le)

lemma SupportedAction.drift [Keel] (w : GrowthWeight a P) (hf : SupportedAction P c f) (hc : 0 < c) (x y) :
    dist (f x) (f y) ≤ c * P x * Real.exp (a*dist x y) * dist x y := by
  apply (hf.stretch w hc x y).trans
  have := w.pos x
  gcongr
  exact poly_exp dist_nonneg w.nn

lemma radialWeight_mul_sq (x y : k.Plane) (a : ℝ) :
    halo x a y ^ 2 = halo x (2*a) y := by rw [two_mul,radialWeight_mul,sq]

lemma radialWeight_mono (x y : k.Plane) {a b} (h : a ≤ b) : halo x a y ≤ halo x b y :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (soft_nonneg ..))

lemma GrowthWeight.square (w : GrowthWeight a P) (x y) :
    P y ^ 2 ≤ P x ^ 2 * Real.exp a ^ 2 * halo x (2*a) y := by
  rw [←radialWeight_mul_sq,←mul_pow,←mul_pow,mul_assoc]
  exact pow_le_pow_left₀ (w.pos y).le ((w.drift x y).trans
    (mul_le_mul_of_nonneg_left (radialWeight_lower _ w.nn _) (w.pos x).le)) _

lemma SupportedAction.square [Keel] (w : GrowthWeight a P) (hf : SupportedAction P c f) (hc : 0 < c) (x y) :
    dist (f x) (f y)^2 ≤ (c * P x * Real.exp a)^2 * (halo x (2*a+2) y - 1) := calc
  _ ≤ (c * P x * (Real.exp a * halo x a y) * dist x y)^2 :=
    pow_le_pow_left₀ dist_nonneg ((hf.drift w hc x y).trans (by
      have := w.pos x
      gcongr
      exact radialWeight_lower _ w.nn _)) _
  _ = (c * P x * Real.exp a)^2 * (halo x a y ^ 2 * dist x y ^ 2) := by ring
  _ ≤ _ := by
    rw [radialWeight_mul_sq,radialWeight_mul x (2*a)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left (radialWeight_two x y) (halo_pos x (2*a) y).le,
      radialWeight_one x (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) w.nn) y]

def Stride (v : ℝ) :=
  0 < v ∧ ∀ {k : Kind} (x y : k.Plane), ∃ g : k.Plane ≃ᵢ k.Plane,
    Hol g ∧ g x = y ∧ ∀ z,
      dist z (g z) ≤ v * Real.exp (v * dist x z) * dist x y

lemma stride [QuotientMetricLaws] : ∃ v, Stride v := by
  obtain ⟨v,vp,h⟩ := QuotientMetricLaws.move
  refine ⟨v,vp,fun {k} x y => ?_⟩
  obtain ⟨g,hg,j,i,e,l⟩ := h x y
  exact ⟨⟨Equiv.ofBijective g ⟨i.injective,j⟩,i⟩,hg,e,l⟩

def isometryFactor (v a : ℝ) := v * Real.exp (2*a) * Real.exp (3*a+v)

lemma SupportedAction.shift [Keel] (w : GrowthWeight a P) (hf : SupportedAction P 1 f)
    {v} (hv : Stride v) {x y} (h : dist x y ≤ 2) :
    ∃ g : k.Plane ≃ᵢ k.Plane, Hol g ∧ g x = y ∧ ∀ z,
      dist (f z) (f (g z)) ^ 2 ≤ (isometryFactor v a * P x * dist x y)^2 *
        halo x (2*(3*a+v)) z := by
  obtain ⟨g,hg,e,u⟩ := hv.2 x y
  refine ⟨g,hg,e,fun z => ?_⟩
  have t : dist z (g z) ≤ 2 + 2*dist x z := by
    have l := dist_triangle x (g x) (g z)
    rw [g.dist_eq,e] at l
    linarith [dist_comm z x, dist_triangle z x (g z)]
  have vp := hv.1
  have an := w.nn
  have px := w.pos x
  have pz := w.pos z
  rw [←radialWeight_mul_sq,←mul_pow]
  apply pow_le_pow_left₀ dist_nonneg
  apply (hf.drift w zero_lt_one z (g z)).trans
  calc
    _ ≤ 1 * (P x * Real.exp (a*dist x z)) * Real.exp (a*(2+2*dist x z)) *
        (v * Real.exp (v*dist x z) * dist x y) := by
      gcongr
      · exact w.drift x z
      · exact u z
    _ = v * Real.exp (2*a) * P x * dist x y * Real.exp ((3*a+v)*dist x z) := by
      rw [show (3*a+v)*dist x z = (a*dist x z + a*(2*dist x z)) + (v*dist x z) by ring,
        mul_add a 2 (2*_), mul_comm a 2]
      simp only [Real.exp_add]
      ring
    _ ≤ v * Real.exp (2*a) * P x * dist x y * (Real.exp (3*a+v) * halo x (3*a+v) z) :=
      mul_le_mul_of_nonneg_left (radialWeight_lower _ (by positivity) _) (by positivity)
    _ = _ := by unfold isometryFactor; ring

def Reach (P : k.Plane → ℝ) (c : ℝ) (f : k.Plane → X) :=
  ∀ x y, dist x y ≤ 1 → dist (f x) (f y) ≤ c * P x * dist x y

lemma Reach.veil (w : GrowthWeight a P) (hf : Reach P c f) : SupportedAction P c f := by
  intro x b hb
  filter_upwards [(((w.continuous.tendsto x).comp
    (continuous_fst.tendsto (x,x))).const_mul c).eventually (eventually_lt_nhds hb),
    ((continuous_fst.dist continuous_snd).tendsto (x,x)).eventually
      (eventually_le_nhds (by simp : dist (x,x).1 (x,x).2 < 1))]
    with z hz d using (hf _ _ d).trans (mul_le_mul_of_nonneg_right hz.le dist_nonneg)

lemma reach_dense [CompleteSpace X] (w : GrowthWeight a P)
    {s : Set k.Plane} (hs : Dense s)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2 → dist (f x) (f y) ≤ c * P x * dist x y) :
    ∃ g, Reach P c g ∧ EqOn g f s := by
  have nb (x) : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hs x)
  let l x y := (𝓝[s] x) ×ˢ (𝓝[s] y)
  have ij (x y) : Tendsto Prod.fst (l x y) (𝓝 x) ∧ Tendsto Prod.snd (l x y) (𝓝 y) :=
    ⟨tendsto_fst.mono_right nhdsWithin_le_nhds,tendsto_snd.mono_right nhdsWithin_le_nhds⟩
  have le {x y} (d : dist x y ≤ 1) :
      ∀ᶠ z in l x y, dist (f z.1) (f z.2) ≤ c * P z.1 * dist z.1 z.2 := by
    filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin,
      tendsto_snd.eventually eventually_mem_nhdsWithin,
      ((ij x y).1.dist (ij x y).2).eventually (eventually_le_nhds
        (d.trans_lt (by norm_num : (1:ℝ) < 2)))]
      with z hz hz' dd using h _ hz _ hz' dd
  have tend (x y) := (((w.continuous.tendsto x).comp (ij x y).1).const_mul c).mul
    ((ij x y).1.dist (ij x y).2)
  have e x : ∃ b, Tendsto f (𝓝[s] x) (𝓝 b) := by
    rw [←cauchy_map_iff_exists_tendsto,cauchy_map_iff,tendsto_uniformity_iff_dist_tendsto_zero]
    have r := tend x x
    rw [dist_self,mul_zero] at r
    exact ⟨inferInstance,squeeze_zero' (.of_forall fun _ => dist_nonneg) (le (by simp)) r⟩
  choose g hg using e
  refine ⟨g,fun x y d => le_of_tendsto_of_tendsto
    (((hg x).comp tendsto_fst).dist ((hg y).comp tendsto_snd)) (tend x y) (le d),
    fun x hx => tendsto_nhds_unique ((hg x).mono_left (pure_le_nhdsWithin hx))
      (tendsto_pure_nhds ..)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
