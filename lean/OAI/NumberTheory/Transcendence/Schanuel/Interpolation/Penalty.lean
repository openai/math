module

public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Estimate
import OAI.NumberTheory.Transcendence.Schanuel.Growth.ContinuousRepresentatives

/-!
# A matching penalty

Take the infimum of φ(w) + d(x,a(w)) + d(y,b(w)) over witnesses w. Continuous selection of
approximate witnesses on loops transfers the submean inequality to this infimum.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open CAT MeasureTheory
open scoped unitInterval

structure Hull (W : Type*) [TopologicalSpace W] where
  mix : W → W → I → W
  zero : ∀ a b, mix a b 0 = a
  one : ∀ a b, mix a b 1 = b
  cont : Continuous (fun p : W × W × I => mix p.1 p.2.1 p.2.2)
  center : C(Circle, W) → W

namespace Hull

variable {W V : Type*} [TopologicalSpace W] [TopologicalSpace V]
variable {X Y : Type*} [MetricSpace X] [Space X] [WSpace X]
    [MetricSpace Y] [Space Y] [WSpace Y]
variable (H : Hull W) (G : Hull V)

structure Plot (a : W → X) : Prop where
  continuous : Continuous a
  map (p q t) : a (H.mix p q t) = chord (a p) (a q) t
  halo (u : C(Circle, W)) : OrbitDisk (fun z => a (u z)) (a (H.center u))

structure Meter (φ : W → ℝ) : Prop where
  nonneg (p) : 0 ≤ φ p
  continuous : Continuous φ
  convex (p q t) : φ (H.mix p q t) ≤ (1 - t : ℝ) * φ p + t * φ q
  submean (u : C(Circle, W)) :
    φ (H.center u) ≤ ∫ z, φ (u z) ∂circleMeasure

def prod : Hull (W × V) where
  mix p q t := (H.mix p.1 q.1 t,G.mix p.2 q.2 t)
  zero _ _ := Prod.ext (H.zero ..) (G.zero ..)
  one _ _ := Prod.ext (H.one ..) (G.one ..)
  cont :=
    (H.cont.comp (continuous_fst.fst.prodMk
      (continuous_snd.fst.fst.prodMk continuous_snd.snd))).prodMk
    (G.cont.comp (continuous_fst.snd.prodMk
      (continuous_snd.fst.snd.prodMk continuous_snd.snd)))
  center u := (H.center ⟨_, u.continuous.fst⟩, G.center ⟨_, u.continuous.snd⟩)

theorem Plot.fst {H : Hull W} {a} (ha : H.Plot (X := X) a) :
    (H.prod G).Plot (fun p => a p.1) :=
  ⟨ha.continuous.comp continuous_fst,
    fun _ _ _ => ha.map .., fun u => ha.halo ⟨_, u.continuous.fst⟩⟩

theorem Plot.snd {G : Hull V} {a} (ha : G.Plot (X := X) a) :
    (H.prod G).Plot (fun p => a p.2) :=
  ⟨ha.continuous.comp continuous_snd,
    fun _ _ _ => ha.map .., fun u => ha.halo ⟨_, u.continuous.snd⟩⟩

theorem plot_const (x : X) : H.Plot (fun _ => x) :=
  ⟨continuous_const, fun _ _ _ => (chord_same ..).symm,
    fun _ => ⟨continuous_const,wCenter_const _⟩⟩

variable {H} {a : W → X} {b : W → Y} {φ ψ : W → ℝ}

theorem Plot.comp (ha : H.Plot a) {f : X → Y} (hi : Isometry f) (hw : WMap f) :
    H.Plot (fun w => f (a w)) :=
  ⟨hw.continuous.comp ha.continuous, fun _ _ _ => by rw [ha.map, hi.map_chord],
   fun u => (ha.halo u).map hw⟩

theorem Meter.add (hp : H.Meter φ) (hq : H.Meter ψ) :
    H.Meter (fun w => φ w + ψ w) where
  nonneg w := add_nonneg (hp.nonneg w) (hq.nonneg w)
  continuous := hp.continuous.add hq.continuous
  convex p q t := by linarith [hp.convex p q t,hq.convex p q t]
  submean u := by
    rw [integral_add]
    · exact add_le_add (hp.submean u) (hq.submean u)
    · exact loop_integrable (hp.continuous.comp u.continuous)
    · exact loop_integrable (hq.continuous.comp u.continuous)

theorem Meter.smul (hp : H.Meter φ) {r : ℝ} (hr : 0 ≤ r) :
    H.Meter (fun w => r * φ w) where
  nonneg w := mul_nonneg hr (hp.nonneg w)
  continuous := hp.continuous.const_mul _
  convex p q t := by linear_combination r * hp.convex p q t
  submean u := by rw [integral_const_mul]; gcongr; exact hp.submean u

section
variable (φ a b)

/-- Matching price. Data: witness charge, witness images. -/
def price (x : X) (y : Y) : ℝ :=
  ⨅ w, φ w + dist x (a w) + dist y (b w)

end

variable (hp : H.Meter φ)

include hp in
omit [Space X] [WSpace X] [Space Y] [WSpace Y] in
theorem Meter.price_le (w : W) (x : X) (y : Y) :
    price a b φ x y ≤ φ w + dist x (a w) + dist y (b w) := by
  apply ciInf_le _ w
  use 0
  rintro _ ⟨p,rfl⟩
  have := hp.nonneg p
  positivity

variable [Nonempty W]

omit [TopologicalSpace W] [Space X] [WSpace X] [Space Y] [WSpace Y] in
theorem price_approx (a : W → X) (b : W → Y) (φ : W → ℝ) (x : X) (y : Y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ w, φ w + dist x (a w) + dist y (b w) < price a b φ x y + ε :=
  exists_lt_of_ciInf_lt (lt_add_of_pos_right (price a b φ x y) he)

include hp

omit [Space X] [WSpace X] [Space Y] [WSpace Y] in
private theorem Meter.lip (x : X) (y : Y) (x' : X) (y' : Y) :
    price a b φ x y ≤ price a b φ x' y' + dist x x' + dist y y' := by
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
  refine le_ciInf (fun w => ?_)
  linarith [hp.price_le (a:=a) (b:=b) w x y, dist_triangle x x' (a w), dist_triangle y y' (b w)]

omit [Space X] [WSpace X] [Space Y] [WSpace Y] in
private theorem Meter.pc : Continuous (Function.uncurry (price a b φ)) := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x,y⟩ ⟨x',y'⟩
  simp only [Function.uncurry_apply_pair, Real.dist_eq, NNReal.coe_ofNat, Prod.dist_eq]
  rw [abs_le]
  constructor <;>
    linarith [hp.lip (a:=a) (b:=b) x y x' y', hp.lip (a:=a) (b:=b) x' y' x y,
      dist_comm x x', dist_comm y y', le_max_left (dist x x') (dist y y'),
      le_max_right (dist x x') (dist y y')]

private theorem Meter.select (ha : H.Plot a) (hb : H.Plot b)
    {f : Circle → X} {g : Circle → Y}
    (hf : Continuous f) (hg : Continuous g) {ε : ℝ} (he : 0 < ε) :
    ∃ u : C(Circle, W), ∀ z,
      φ (u z) + dist (f z) (a (u z)) + dist (g z) (b (u z)) ≤ price a b φ (f z) (g z) + ε := by
  let S (z : Circle) (w : W) :=
    φ w + dist (f z) (a w) + dist (g z) (b w) ≤ price a b φ (f z) (g z) + ε
  obtain ⟨u,cu,h⟩ : ∃ u : Circle → W, Continuous u ∧ ∀ z, S z (u z) := by
    apply Growth.mix_select H.mix H.zero H.one H.cont
    · intro z p q sp sq t
      unfold S at *
      rw [ha.map,hb.map]
      have d1 := dist_chord_le (f z) (f z) (a p) (a q) t
      have d2 := dist_chord_le (g z) (g z) (b p) (b q) t
      rw [chord_same] at d1 d2
      have ht : 0 ≤ 1 - (t:ℝ) := sub_nonneg.mpr t.property.2
      have ht0 := unitInterval.nonneg t
      linear_combination d1 + d2 + hp.convex p q t + (1 - (t:ℝ))*sp + (t:ℝ)*sq
    · intro z
      obtain ⟨w,hw⟩ := price_approx a b φ (f z) (g z) he
      refine ⟨fun _ => w,continuous_const,?_⟩
      have o : IsOpen {t | φ w + dist (f t) (a w) + dist (g t) (b w) <
          price a b φ (f t) (g t) + ε} :=
        isOpen_lt (by fun_prop) ((hp.pc.comp (hf.prodMk hg)).add continuous_const)
      filter_upwards [o.mem_nhds hw] with t ht
      exact le_of_lt ht
  exact ⟨⟨u,cu⟩,h⟩

theorem Meter.penalty (ha : H.Plot a) (hb : H.Plot b) : Penalty (price a b φ) where
  nonneg x y := le_ciInf (fun w => by have := hp.nonneg w; positivity)
  lip := hp.lip
  continuous := hp.pc
  submean {x y f g} hf hg := by
    refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨u,hu⟩ := hp.select ha hb hf.continuous hg.continuous he
    refine (hp.price_le (H.center u) x y).trans ?_
    refine le_trans (add_le_add
      (add_le_add (hp.submean u) (hf.dist_le (ha.halo u))) (hg.dist_le (hb.halo u))) ?_
    have i := loop_integrable (hp.continuous.comp u.continuous)
    have ia := loop_integrable (hf.continuous.dist (ha.halo u).continuous)
    have ib := loop_integrable (hg.continuous.dist (hb.halo u).continuous)
    have ip : Integrable (fun z => price a b φ (f z) (g z)) circleMeasure :=
      loop_integrable (hp.pc.comp (hf.continuous.prodMk hg.continuous))
    have h := integral_mono ((i.add ia).add ib) (ip.add (integrable_const ε)) hu
    rw [integral_add' (i.add ia) ib, integral_add' i ia, integral_add' ip,
      integral_const, probReal_univ, one_smul] at h
    · exact h
    · exact integrable_const _

end Hull

theorem Penalty.comp {X Y X' Y' : Type*} [MetricSpace X] [MetricSpace Y] [WSpace X] [WSpace Y]
    [MetricSpace X'] [MetricSpace Y'] [WSpace X'] [WSpace Y']
    {P : X → Y → ℝ} (h : Penalty P)
    {a : X' → X} {b : Y' → Y}
    (ha : WMap a) (hb : WMap b) (ia : Isometry a) (ib : Isometry b) :
    Penalty (fun x y => P (a x) (b y)) where
  nonneg _ _ := h.nonneg ..
  lip _ _ _ _ := (h.lip ..).trans (by rw [ia.dist_eq, ib.dist_eq])
  continuous := h.continuous.comp
    ((ha.continuous.comp continuous_fst).prodMk (hb.continuous.comp continuous_snd))
  submean hu hv := h.submean (hu.map ha) (hv.map hb)

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
