module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorAPI
public import OAI.NumberTheory.Langlands.LMS.CenterAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Plate
import OAI.NumberTheory.Langlands.LMS.CenterFlow
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PaintProof
import OAI.NumberTheory.Langlands.Tile
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Proof of PictureAPI
-/

/-!
## Stock plates and the beam

Stock plates specify centered sensors. Their flow is explicit: add the
square to the stock body. Consequently squared distances measured
transversally are computed by the angular cost formula.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open MT Analysis.Langlands.Square _root_.Filter Topology EN
open Bose (Body Band)

variable {K : Type} [Field K] {T : Thermal K} {G : Geo finiteKit}

lemma Model.body_poly (M : Model T) (L : Lab finiteKit) (B : Body) :
    (T.body L B).pt M = M.poly (register (replica L)) B := by
  rw [Panel.pt,Thermal.body_raw]
  rfl

variable [SensorAPI] {ι : Type} [Fintype ι]
  {p p' : Plate ι} {q : ℕ} {b : ι → ℝ}
  {r t : ℝ} {B B' : Body} {f f' : ι → ℂ → ℝ} {L : Lab finiteKit}
  {y : T.Tag → ι → L → K}

namespace Plate.Stock

lemma valid_sensor (h : Stock q b p t B f) (M : Model T) (hy : T.Fresh q y) :
    (T.sensor L B f y).Valid M :=
  M.sensorLaw.valid L hy B (fun i => ⟨_,h.valid i⟩)

lemma dist_sq (h : Stock q b p t B f) (h' : Stock q b p' t B' f')
    (M : Model T) (hy : T.Fresh q y) :
    dist ((T.sensor L B f y).pt M) ((T.sensor L B' f' y).pt M)^2 =
      area * cost (logCard L) p p' :=
  (M.sensorLaw.metric L hy B B' (fun i => ⟨_,h.valid i,h'.valid i⟩)).trans (h.cost_eq h' _)

lemma dist_same (h : Stock q b p r B f) (h' : Stock q b p t B' f')
    (M : Model T) (hy : T.Fresh q y) :
    dist ((T.sensor L B f y).pt M) ((T.sensor L B' f' y).pt M) =
      |r - t| * √(area * logCard L) := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  have h₁ := h.add r
  have h₂ := h'.add t
  rw [sub_self] at h₁ h₂
  rw [h₁.dist_sq h₂ M hy,mul_pow,sq_abs,Real.sq_sqrt
    (mul_nonneg area_pos.le (logCard_nonneg _))]
  simp [cost,crossEnergy,Plate.add]
  ring

lemma flow (h : Stock q b p r B f) {u : ℝ} (hu : 0 ≤ u)
    (h' : Stock q b p (r+u) B' f') (M : Model T) (hy : T.Fresh q y) :
    LMS.flow (M.square _) ((T.sensor L B f y).pt M) u =
      (T.sensor L B' f' y).pt M := by
  let d := M.square (register (replica L))
  let x := (T.sensor L B f y).pt M
  let z := (T.sensor L B' f' y).pt M
  let e : Plate ι := ⟨fun _ => -r,0⟩
  let D := √(area * cost (logCard L) e p)
  unfold LMS.flow
  apply Tendsto.limUnder_eq
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun s => u / s * D) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id (a := u)).mul_const D
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [eventually_gt_atTop u] with s hs
  change dist (interp x (d s) (u/s)) z ≤ _
  have hs0 := hu.trans_lt hs
  let Bs := B + Body.square (r+s - r)
  let w := (T.sensor L Bs f y).pt M
  have hw := h.later (show r ≤ r+s by linarith)
  have hd : Stock q b e (r+s) (Body.square s) (fun _ => 0) := by
    refine ⟨?_, ?_, fun _ => Band.zero (Real.exp_pos _) _⟩
    · intro a ha
      simp [e,Body.square_apply _ hs0.le,D_dir ha]
    · intro i
      exact Eventually.of_forall fun _ => by simp [e,shadow]
  have hdw : dist (d s) w = D := by
    have hc := hd.dist_sq hw M hy
    rw [Thermal.sensor_zero, Model.body_poly] at hc
    exact (Real.sqrt_sq dist_nonneg).symm.trans (congrArg Real.sqrt hc)
  have ht₀ : 0 ≤ u / s := by positivity
  have ht₁ : u / s ≤ 1 := (div_le_one hs0).mpr hs.le
  have hz : z = interp x w (u/s) := by
    apply eq_interp ht₀ ht₁
    · unfold x w z
      rw [h'.dist_same h M hy,h.dist_same hw M hy,
        add_sub_cancel_left, sub_add_cancel_left, abs_neg,
        abs_of_pos hs0, abs_of_nonneg hu, ← mul_assoc, div_mul_cancel₀ _ hs0.ne']
    · unfold x w z
      rw [h'.dist_same hw M hy,h.dist_same hw M hy,
        add_sub_add_left_eq_sub, sub_add_cancel_left, abs_neg,
        abs_of_pos hs0, abs_of_neg (sub_neg.mpr hs),
        ← mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hs0.ne', neg_sub]
  rw [hz]
  simpa [hdw] using dist_interp_interp_le x (d s) x w ht₀ ht₁

/-- At common start time, use the metric field of the beam. -/
lemma show_same_time (h : Stock q b p t B f) (h' : Stock q b p' t B' f')
    (C : Input T G) (hy : T.Fresh q y) :
    dist (C.showPanel (T.sensor L B f y)) (C.showPanel (T.sensor L B' f' y))^2 =
      cost (logCard L) p p' := by
  have ht := C.beam.metric L _ _
    (h.valid_sensor C.M hy).centered (h'.valid_sensor C.M hy).centered
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with s hs
  have h₁ := h.later (le_add_of_nonneg_right hs)
  have h₂ := h'.later (le_add_of_nonneg_right hs)
  erw [h.flow hs h₁ C.M hy,h'.flow hs h₂ C.M hy,h₁.dist_sq h₂ C.M hy,
    mul_div_cancel_left₀ _ area_pos.ne']

lemma show_later (h : Stock q b p r B f) (h' : Stock q b p t B' f') (hr : r ≤ t)
    (C : Input T G) (hy : T.Fresh q y) :
    warm (warm (C.showPanel (T.sensor L B f y)) (-r)) t =
      C.showPanel (T.sensor L B' f' y) := by
  have hu : 0 ≤ -r + t := by linarith
  have hs : r + (-r+t) = t := by ring
  rw [← hs] at h'
  unfold Input.showPanel
  rw [warm_warm, ← C.beam.flows L _ (h.valid_sensor C.M hy).centered hu]
  exact congrArg _ (h.flow hu h' C.M hy)

lemma metric (h : Stock q b p r B f) (h' : Stock q b p' t B' f')
    (C : Input T G) (hy : T.Fresh q y) :
    dist (warm (C.showPanel (T.sensor L B f y)) (-r))
      (warm (C.showPanel (T.sensor L B' f' y)) (-t))^2 = cost (logCard L) p p' := by
  have h₁ := h.later (le_max_left r t)
  have h₂ := h'.later (le_max_right r t)
  rw [← dist_warm _ _ (max r t),h.show_later h₁ (le_max_left ..) C hy,
    h'.show_later h₂ (le_max_right ..) C hy]
  exact h₁.show_same_time h₂ C hy

end Plate.Stock

open Plate in
lemma Model.flow_sensor (M : Model T) (hy : T.Fresh q y) (B : Body)
    (hf : ∀ i, ∃ a, Band a (q*a) (f i)) (ht : 0 ≤ t) :
    LMS.flow (M.square _) ((T.sensor L B f y).pt M) t =
      (T.sensor L (B + Body.square t) f y).pt M := by
  choose b hb using fun i => valid_exists (hf i).choose_spec
  let p : Plate ι := ⟨outline B 0, fun i => shadow (f i)⟩
  have h : Stock q b p 0 B f := ⟨outline_realized B 0, fun _ => .rfl, hb⟩
  exact h.flow ht (by simpa using h.later ht) M hy

lemma Input.register_rate (C : Input T G) (A : Lab finiteKit) : G.rate A = logCard A := by
  rw [C.beam.rate, ← C.beam.start]
  change dist (C.M.poly (register (replica A)) (Body.square 1))
    (C.M.poly (register (replica A)) (Body.square 0)) ^ 2 / area = _
  rw [← C.M.body_poly, ← C.M.body_poly, C.M.sensorLaw.body_metric,
    Body.energy_square zero_le_one le_rfl]
  simp [area_pos.ne']

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread

/-!
## Reading the limit of stock plates

* Canonical approximants of a good plate have Cauchy readings by
  continuity of cost. The limit is the picture.
* The metric formula and warming formula extend.
* The lens (empty plate) satisfies the polygon identities.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Langlands

open MT Analysis.Langlands.Square _root_.Filter Topology Langlands.EN
open Langlands.Bose (Body Band)

variable {K : Type} [Field K] {T : Thermal K} {G : Geo finiteKit}
  {ι : Type} {q : ℕ} {L : Lab finiteKit} {y : T.Tag → ι → L → K}

namespace Plate

variable [SensorAPI] [Fintype ι]
  {p p' : Plate ι} {P : ℕ → Plate ι} {b : ι → ℝ}
  (C : Input T G)

noncomputable def view (y : T.Tag → ι → L → K) (p : Plate ι) (n : ℕ) : State G L :=
  warm (C.showPanel (T.sensor L (sketch p.tap n) (fun i => paint (p.ink i) n) y)) (-(n:ℝ))

omit [SensorAPI] in
lemma develop_close {P' : ℕ → Plate ι}
    {X : Type} [PseudoMetricSpace X] {u v : ℕ → X}
    (hp : Develop q b P p) (hp' : Develop q b P' p) (k : ℝ)
    (h : ∀ n, dist (u n) (v n)^2 = cost k (P n) (P' n)) :
    Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0) := by
  have ht := (hp.cost_limit hp' k).sqrt
  rw [cost_self, Real.sqrt_zero] at ht
  refine ht.congr fun n => ?_
  rw [← h, Real.sqrt_sq dist_nonneg]

lemma Good.view_metric (h : Good q b p) (h' : Good q b p') (hy : T.Fresh q y) (n m) :
    dist (view C y p n) (view C y p' m)^2 = cost (logCard L) (p.approx n) (p'.approx m) :=
  (h.stock hy.q_pos n).metric (h'.stock hy.q_pos m) C hy

lemma Good.view_tends (h : Good q b p) (hy : T.Fresh q y) :
    Tendsto (view C y p) atTop (𝓝 (C.picture L p.tap p.ink y)) := by
  change Tendsto _ _ (𝓝 (limUnder atTop (view C y p)))
  apply CauchySeq.tendsto_limUnder
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq, tendsto_iff_seq_tendsto]
  intro x hx
  have ha := h.approx hy.q_pos
  refine develop_close (ha.comp hx.fst) (ha.comp hx.snd) (logCard L) ?_
  intro n
  exact h.view_metric C h hy _ _

lemma Good.metric (h : Good q b p) (h' : Good q b p') (hy : T.Fresh q y) :
    dist (C.picture L p.tap p.ink y) (C.picture L p'.tap p'.ink y)^2 =
      cost (logCard L) p p' := by
  have ht := (h.approx hy.q_pos).cost_limit (h'.approx hy.q_pos) (logCard L)
  have hd := ((h.view_tends C hy).dist (h'.view_tends C hy)).pow 2
  exact tendsto_nhds_unique (hd.congr fun n => h.view_metric C h' hy n n) ht

lemma Develop.picture_limit (h : Develop q b P p) (hp : Good q b p)
    (hy : T.Fresh q y) :
    Tendsto (fun n => C.picture L (P n).tap (P n).ink y) atTop
      (𝓝 (C.picture L p.tap p.ink y)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact develop_close h hp.const (logCard L) (fun n => (h.good n).metric C hp hy)

lemma Stock.realized {t B f} (h : Stock q b p t B f)
    (ht : IsTap p.tap) (hy : T.Fresh q y) :
    warm (C.picture L p.tap p.ink y) t = C.showPanel (T.sensor L B f y) := by
  have hp := h.good hy.q_pos ht
  suffices he : C.picture L p.tap p.ink y = warm (C.showPanel (T.sensor L B f y)) (-t) by
    rw [he, warm_warm_neg]
  apply tendsto_nhds_unique (hp.view_tends C hy)
  rw [tendsto_iff_dist_tendsto_zero]
  exact develop_close (hp.approx hy.q_pos) hp.const (logCard L)
    (fun n => (hp.stock hy.q_pos n).metric h C hy)

lemma Good.warm_picture (h : Good q b p) (hy : T.Fresh q y) (u : ℝ) :
    warm (C.picture L p.tap p.ink y) u = C.picture L (p.add u).tap (p.add u).ink y := by
  have ha := (h.approx hy.q_pos).add u
  have ht := (h.view_tends C hy).warm (tendsto_const_nhds (x := u))
  refine tendsto_nhds_unique (ht.congr ?_) (ha.picture_limit C (h.add u) hy)
  intro n
  have hr := ((h.stock hy.q_pos n).add u).realized C (ha.good n).ht hy
  rw [view, ← hr,warm_warm,warm_warm, show (n:ℝ) - u + (-n + u) = 0 by ring,warm_zero]

end Plate

open Plate

namespace Input

variable [SensorAPI] (C : Input T G) {p : Profile}

/-- Plain-polygon approximation works with any empty-upgrade picture. -/
lemma plain [Fintype ι] (hp : IsTap p) (hy : T.Fresh q y) :
    Tendsto (fun n : ℕ => warm (C.showPanel (T.body L (sketch p n))) (-(n:ℝ))) atTop
      (𝓝 (C.picture L p 0 y)) := by
  let r : Plate ι := ⟨p,0⟩
  have hr : Good q 0 r := ⟨hp,fun _ => mask_zero _⟩
  refine (hr.view_tends C hy).congr fun n => ?_
  simp [view,r,paint_zero]

omit [SensorAPI] in
lemma empty : T.Fresh 2 (0 : T.Tag → Empty → L → K) :=
  fun _ _ => .empty

lemma lens_limit (A : Lab finiteKit) (hp : IsTap p) :
    Tendsto (fun n : ℕ => warm (C.showPanel (T.body A (sketch p n))) (-(n:ℝ))) atTop
      (𝓝 (C.lens A p)) :=
  C.plain hp empty

lemma picture_zero [Fintype ι] (hp : IsTap p) (hy : T.Fresh q y) :
    C.picture L p 0 y = C.lens L p :=
  tendsto_nhds_unique (C.plain hp hy) (C.lens_limit L hp)

lemma lens_zero (A : Lab finiteKit) : C.lens A 0 = 0 := by
  let r : Plate Empty := ⟨0,0⟩
  have hr : Stock 2 0 r 0 0 (fun _ => 0) :=
    ⟨by intro; simp [r], fun i => i.elim, fun i => i.elim⟩
  have hs := hr.realized C (.const 0) (empty (L := A))
  rw [warm_zero,Thermal.sensor_zero,showPanel,C.M.sensorLaw.body_zero] at hs
  exact hs.trans (C.beam.zero A)

variable [PolygonAPI]

lemma lens_push {A B : Lab finiteKit} (e : A.Gate B) (hp : IsTap p) :
    push e (C.lens A p) = C.lens B p := by
  refine tendsto_nhds_unique (((C.lens_limit A hp).pushState e).congr ?_) (C.lens_limit B hp)
  intro n
  rw [push_warm, showPanel, showPanel, ← C.beam.act e _
    (C.M.sensorLaw.body_valid ..).centered]
  apply congrArg (fun x => warm (C.beam.wk B x) _)
  rw [C.M.body_poly,C.M.body_poly]
  exact C.M.polyLaw.act ..

lemma lens_tensor (A B : Lab finiteKit) (hp : IsTap p) :
    C.lens (A.prod B) p = C.lens A p ⊗ₑ C.lens B p := by
  refine tendsto_nhds_unique (C.lens_limit (A.prod B) hp)
    (((C.lens_limit A hp).tens (C.lens_limit B hp)).congr ?_)
  intro n
  unfold showPanel
  rw [← warm_tens, ← C.beam.mul A B _ _ (C.M.sensorLaw.body_valid ..).centered
    (C.M.sensorLaw.body_valid ..).centered]
  apply congrArg (fun x => warm (C.beam.wk (A.prod B) x) _)
  rw [C.M.body_poly,C.M.body_poly,C.M.body_poly]
  erw [← C.M.polyLaw.mul]
  exact C.M.polyLaw.act ..

end Input
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread

/-!
## Film transport and completion of PictureAPI
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open MT Analysis.Langlands.Square _root_.Filter Topology EN Plate

variable {K : Type} [Field K] {T : Thermal K} {G : Geo finiteKit}
  (C : Input T G)

namespace Input

lemma film_metric {A} {x y : State G A} {F H} (hx : C.Film x F) (hy : C.Film y H) :
    Tendsto (fun t => dist ((F t).pt C.M) ((H t).pt C.M) ^ 2 / area) atTop
      (𝓝 (dist x y ^ 2)) := by
  obtain ⟨r,⟨hF,eF,laterF⟩,hH,eH,laterH⟩ := (hx.and hy).exists
  rw [← dist_warm x y r, ← eF, ← eH]
  have ht := C.beam.metric A _ _ hF.centered hH.centered
  refine (ht.comp (tendsto_atTop_add_const_right atTop (-r) tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop r] with t hr
  rw [laterF t hr, laterH t hr, sub_eq_add_neg]
  rfl

variable [SensorAPI]

lemma show_gate {A B} {x : Panel T A} (hx : x.Valid C.M) (e : A.Gate B) :
    C.showPanel (x.gate e) = push e (C.showPanel x) := by
  unfold showPanel
  rw [(C.M.sensorLaw.gate hx e).2]
  exact C.beam.act e _ hx.centered

lemma show_prod {A B} {x : Panel T A} {y : Panel T B}
    (hx : x.Valid C.M) (hy : y.Valid C.M) :
    C.showPanel (x.prod y) = C.showPanel x ⊗ₑ C.showPanel y := by
  unfold showPanel
  rw [(C.M.sensorLaw.prod hx hy).2]
  exact C.beam.mul A B _ _ hx.centered hy.centered

omit [SensorAPI] in
lemma square_ray (A) : IsGeoRay (C.M.square A) := by
  intro s t hs ht
  rw [C.beam.start]
  exact C.beam.speed A hs ht

variable [PolygonAPI] [LMS.CenterAPI.{0}]

omit [SensorAPI] in
lemma flow_act {A B} (e : Row.Iso A B) (x : C.M.sys A) (t : ℝ) :
    C.M.sys.act e (LMS.flow (C.M.square _) x t) =
      LMS.flow (C.M.square _) (C.M.sys.act e x) t :=
  LMS.act_flow e (C.square_ray _) (C.square_ray _) (fun _ _ => C.M.polyLaw.act ..) x t

omit [SensorAPI] in
lemma flow_mul {A B} (x : C.M.sys A) (y : C.M.sys B)
    (hx : C.M.sys.Centered x) (hy : C.M.sys.Centered y) {t : ℝ} (ht : 0 ≤ t) :
    C.M.sys.mul (LMS.flow (C.M.square _) x t) (LMS.flow (C.M.square _) y t) =
      LMS.flow (C.M.square _) (C.M.sys.mul x y) t :=
  LMS.mul_flow (C.square_ray _) (C.square_ray _) (C.square_ray _)
    (fun _ _ => (C.M.polyLaw.mul ..).symm)
    (fun _ => C.beam.centered _) (fun _ => C.beam.centered _) hx hy ht

lemma film_gate {A B} {x : State G A} {F} (hx : C.Film x F) (e : A.Gate B) :
    C.Film (push e x) (fun t => (F t).gate e) := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp hx
  filter_upwards [eventually_ge_atTop u] with t ht
  obtain ⟨h,e₁,h₁⟩ := hu t ht
  refine ⟨(C.M.sensorLaw.gate h e).1, ?_, ?_⟩
  · rw [C.show_gate h e, e₁,push_warm]
  · intro s hs
    rw [(C.M.sensorLaw.gate h e).2, (C.M.sensorLaw.gate (hu s (ht.trans hs)).1 e).2,
      h₁ s hs]
    exact C.flow_act ..

lemma film_prod {A B} {x : State G A} {y : State G B} {F H}
    (hx : C.Film x F) (hy : C.Film y H) :
    C.Film (x ⊗ₑ y) (fun t => (F t).prod (H t)) := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp (hx.and hy)
  filter_upwards [eventually_ge_atTop u] with t ht
  obtain ⟨⟨h,e₁,h₁⟩,k,e₂,h₂⟩ := hu t ht
  refine ⟨(C.M.sensorLaw.prod h k).1, ?_, ?_⟩
  · rw [C.show_prod h k, e₁,e₂,warm_tens]
  · intro s hs
    have hh := hu s (ht.trans hs)
    have hd := sub_nonneg.mpr hs
    rw [(C.M.sensorLaw.prod h k).2, (C.M.sensorLaw.prod hh.1.1 hh.2.1).2,
      h₁ s hs,h₂ s hs,C.flow_mul _ _ h.centered k.centered hd]
    exact C.flow_act ..

attribute [local irreducible] picture

theorem proof : PictureLaw C where
  rate := C.register_rate
  show_gate := C.show_gate
  show_prod := C.show_prod
  film_gate := C.film_gate
  film_prod := C.film_prod
  film_metric := C.film_metric
  lens_zero := C.lens_zero
  lens_gate e _ hp := C.lens_push e hp
  lens_prod A B _ hp := C.lens_tensor A B hp
  zero _ _ hp _ _ hy := C.picture_zero hp hy
  warm_picture := by
    intro ι _ L p hp y q hy g hg t
    choose I hn h using hg
    choose b hb using fun i => interval_exists (hn i)
    have ht : Good q b ⟨p,g⟩ := ⟨hp, fun i => (h i).widen (hb i)⟩
    exact ht.warm_picture C hy t
  metric := by
    intro ι _ L y q hy p p' hp hp' g g' hg
    choose I hn h h' using hg
    choose b hb using fun i => interval_exists (hn i)
    have ht : Good q b ⟨p,g⟩ := ⟨hp, fun i => (h i).widen (hb i)⟩
    have ht' : Good q b ⟨p',g'⟩ := ⟨hp', fun i => (h' i).widen (hb i)⟩
    exact ht.metric C ht' hy
  realized := by
    intro ι _ L y q hy p t B hp hB g f hf hg
    choose b hb using fun i => valid_exists (hf i).choose_spec
    have hs : Stock q b ⟨p,g⟩ t B f := ⟨hB,hg,hb⟩
    exact hs.realized C hp hy
  film := by
    intro ι _ L y q hy p hp B hB g f hf hg
    choose b hb using fun i => valid_exists (hf i).choose_spec
    obtain ⟨u,hu⟩ := eventually_atTop.mp hB
    have hs (t) (ht : u ≤ t) : Stock q b ⟨p,g⟩ t (B t) f := ⟨hu t ht,hg,hb⟩
    filter_upwards [eventually_ge_atTop u] with t ht
    refine ⟨(hs t ht).valid_sensor C.M hy, ((hs t ht).realized C hp hy).symm, ?_⟩
    intro s hst
    exact ((hs t ht).flow (sub_nonneg.mpr hst)
      (by rw [show t + (s-t) = s by ring]; exact hs _ (ht.trans hst)) C.M hy).symm
  tends := by
    intro ι _ L y q hy p hp ps hps pb pc g gs hg gb gc
    choose I hn h h' using hg
    choose b hb using fun i => interval_exists (hn i)
    have ht : Good q b ⟨p,g⟩ := ⟨hp, fun i => (h i).widen (hb i)⟩
    have ha : Develop q b (fun n => ⟨ps n, gs n⟩) ⟨p,g⟩ :=
      ⟨fun n => ⟨hps n, fun i => (h' i n).widen (hb i)⟩, pb,pc,gb,gc⟩
    exact ha.picture_limit C ht hy

end Input

public theorem pictureAPI_proof [SensorAPI] [PolygonAPI] [LMS.CenterAPI.{0}] :
    PictureAPI where
  law C := C.proof
  body_poly M := M.body_poly
  sensor_flow M _ _ _ _ _ hy B _ hf _ ht := M.flow_sensor hy B hf ht

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
