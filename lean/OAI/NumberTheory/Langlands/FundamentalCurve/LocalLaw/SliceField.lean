module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FiniteBase
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.EdgeOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Fusing

/-!
# Encoding ordinary finite edges as fields

`SliceField`: on each time slice, a normalized mean. This product is
compact; its pairings with continuous measurements on D with compact
support give ordinary edge scores at arbitrary prices (when realized).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal Pointwise
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

/-- Bundle for one field position. -/
abbrev Fiber (t : times D) : Set D := slice t

scoped instance (t : times D) : Nonempty ↥(Fiber t) :=
  let ⟨x,h⟩ := t.property
  ⟨⟨x,h⟩⟩

scoped instance (t : times D) : CompactSpace ↥(Fiber t) :=
  isCompact_iff_compactSpace.mp (isCompact_slice _)

lemma mem_fiber (t : times D) (x : D) : x ∈ Fiber t ↔ tick x = t :=
  ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- Field weight on one slice. -/
def sliceMass (p q : ℝ) (t : times D) :=
  period D * min p (Real.exp t * q)

variable (D) in
abbrev SliceField := (t : times D) → Mean ↥(Fiber t)

namespace SliceField

def test (y : SliceField D) (t : times D) (f : D → ℝ) :=
  (y t).expect (fun x => f x.val)

/-- Predicted score on an edge, at prices p, q. -/
def pairing (y : SliceField D) (p q : ℝ) (f : D → ℝ) :=
  ∑ᶠ t, sliceMass p q t * test y t f

end SliceField

lemma continuous_test (t : times D) (f : D → ℝ) :
    Continuous (fun y : SliceField D => y.test t f) :=
  (Mean.continuous_expect _).comp (continuous_apply _)

variable [AtPrime D]

lemma sliceMass_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (t : times D) :
    0 < sliceMass p q t :=
  mul_pos period_pos (lt_min hp (mul_pos (Real.exp_pos _) hq))

open Classical in
/-- Prolong a function on one slice by zero. -/
def sliceExt {t : times D} (φ : ↥(Fiber t) → ℝ) (x : D) :=
  if h : x ∈ Fiber t then φ ⟨x,h⟩ else 0

variable {f : D → ℝ} {p q : ℝ} {t : times D}

omit [AtPrime D] in
lemma sliceExt_on (φ : ↥(Fiber t) → ℝ) (x : ↥(Fiber t)) :
    sliceExt φ x = φ x := by simp [sliceExt,x.property]

lemma sliceExt_test {φ : ↥(Fiber t) → ℝ} (h : Continuous φ) :
    TestOn (Fiber t) (sliceExt φ) := by
  have h₁ : ContinuousOn (sliceExt φ) (Fiber t) :=
    continuousOn_iff_continuous_domRestrict.mpr (by
      simpa only [Set.domRestrict_eq, Function.comp_def, sliceExt_on])
  have off (x : D) (hx : x ∉ Fiber t) : sliceExt φ x = 0 := dite_eq_right hx
  refine TestOn.of_compact (continuous_iff_continuousAt.mpr fun x => ?_) (isCompact_slice _)
    (subset_refl _) ?_
  · by_cases hx : x ∈ Fiber t
    · exact h₁.continuousAt ((isClopen_slice _).isOpen.mem_nhds hx)
    exact (continuousOn_const.congr off).continuousAt
      ((isClopen_slice _).isClosed.isOpen_compl.mem_nhds hx)
  · exact fun x hx => Classical.byContradiction fun h => hx (off x h)

lemma sliceExt_nonneg {φ : ↥(Fiber t) → ℝ} (h : Continuous φ) (hn : ∀ x, 0 ≤ φ x) :
    NTest (Fiber t) (sliceExt φ) :=
  ⟨sliceExt_test h, fun x => by unfold sliceExt; split; exact hn _; exact le_rfl⟩

omit [AtPrime D] in
lemma test_sliceExt (φ : ↥(Fiber t) → ℝ) (y : SliceField D) :
    y.test t (sliceExt φ) = (y t).expect φ :=
  (y t).congr (sliceExt_on φ)

/-- Compact supports meet only finitely many times. -/
lemma finite_ticks {S : Set D} (h : IsCompact S) :
    ∃ c : Finset (times D), ∀ x ∈ S, tick x ∈ c :=
  let hc := (h.image continuous_tick).finite_of_discrete
  ⟨hc.toFinset, fun _ hx => hc.mem_toFinset.mpr ⟨_,hx,rfl⟩⟩

namespace SliceField

omit [AtPrime D] in
lemma pairing_finset (y : SliceField D) (p q : ℝ) {c : Finset (times D)}
    (h : ∀ x, f x ≠ 0 → tick x ∈ c) :
    y.pairing p q f = ∑ t ∈ c, sliceMass p q t * y.test t f := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro t ht
  contrapose! ht
  have he (x : ↥(Fiber t)) : f x = 0 := by
    by_contra hn
    exact ht (by rw [← (mem_fiber ..).mp x.property]; exact h _ hn)
  simp [test,he]

omit [AtPrime D] in
lemma pairing_slice (y : SliceField D) (p q : ℝ) (hf : TestOn (Fiber t) f) :
    y.pairing p q f = sliceMass p q t * y.test t f := by
  rw [pairing_finset (c := {t}),Finset.sum_singleton]
  exact fun x hx => Finset.mem_singleton.mpr ((mem_fiber ..).mp (hf.mem hx))

lemma continuous_pairing {I : Type*} [TopologicalSpace I] {p q : I → ℝ}
    {y : I → SliceField D} (hp : Continuous p) (hq : Continuous q)
    (hy : Continuous y) (hf : HasCompactSupport f) :
    Continuous (fun i => (y i).pairing (p i) (q i) f) := by
  obtain ⟨c,hc⟩ := finite_ticks hf
  simp_rw [pairing_finset _ _ _ (fun x hx => hc x (subset_tsupport _ hx))]
  exact continuous_finsetSum _ (fun _ _ =>
    (continuous_const.mul (hp.min (continuous_const.mul hq))).mul ((continuous_test ..).comp hy))


omit [AtPrime D] in
lemma pairing_scale (y : SliceField D) (p q : ℝ) {c : ℝ} (hc : 0 ≤ c) (f : D → ℝ) :
    y.pairing (c*p) (c*q) f = c * y.pairing p q f := by
  unfold pairing
  rw [mul_finsum]
  refine finsum_congr fun t => ?_
  unfold sliceMass
  rw [mul_left_comm _ c, ← mul_min_of_nonneg _ _ hc, mul_left_comm _ c, mul_assoc]

lemma test_ext {y z : SliceField D}
    (h : ∀ t f, NTest (Fiber t) f → y.test t f = z.test t f) :
    y = z := by
  funext t
  have hn (φ : ↥(Fiber t) → ℝ) (cf : Continuous φ) (nf : ∀ x, 0 ≤ φ x) :
      (y t).expect φ = (z t).expect φ := by
    simpa only [test_sliceExt] using h _ _ (sliceExt_nonneg cf nf)
  apply Mean.ext
  intro φ cf
  obtain ⟨a,ha⟩ := (isCompact_range cf).bddBelow
  have hφ := hn (fun x => φ x - a) (cf.sub (continuous_const (y := a))) (fun x => sub_nonneg.mpr (ha ⟨x,rfl⟩))
  simpa only [Mean.expect_sub, Mean.expect_const, sub_left_inj] using hφ

lemma pairing_ext {y z : SliceField D} (hp : 0 < p) (hq : 0 < q)
    (h : ∀ f, NTest univ f → y.pairing p q f = z.pairing p q f) : y = z := by
  apply test_ext
  intro t f hf
  apply mul_left_cancel₀ (sliceMass_pos hp hq t).ne'
  rw [← pairing_slice _ _ _ hf.toTestOn, ← pairing_slice _ _ _ hf.toTestOn]
  exact h _ (hf.mono (subset_univ _))

lemma continuous_of_pairing {I : Type*} [TopologicalSpace I] {y : I → SliceField D}
    (hp : 0 < p) (hq : 0 < q)
    (h : ∀ f, NTest univ f → Continuous (fun i => (y i).pairing p q f)) :
    Continuous y := by
  let enc (z : SliceField D) (f : {f // NTest (univ : Set D) f}) := z.pairing p q f.val
  have ce : Continuous enc := continuous_pi fun f =>
    continuous_pairing continuous_const continuous_const continuous_id f.2.hasCompactSupport
  have he : Function.Injective enc := fun _ _ e =>
    pairing_ext hp hq (fun f hf => congrFun e ⟨f,hf⟩)
  rw [(ce.isClosedEmbedding he).isEmbedding.continuous_iff]
  exact continuous_pi fun f => h f.val f.property

section Measure

/-- Compatibility with an actual edge measure. -/
def Realizes (y : SliceField D) (p q : ℝ) (μ : Measure D) : Prop :=
  ∀ f, NTest univ f → (∫ a, f a ∂μ) = y.pairing p q f

lemma realizes_unique {y z : SliceField D} {μ : Measure D}
    (hp : 0 < p) (hq : 0 < q)
    (hy : y.Realizes p q μ) (hz : z.Realizes p q μ) : y = z :=
  pairing_ext hp hq (fun _ hf => (hy _ hf).symm.trans (hz _ hf))

variable {μ : Measure D}

/-- Slice normalization, also reusable for other densities. -/
lemma sliceMean (hm : LocFin univ μ) {m : ℝ} (mp : 0 < m)
    (ht : μ (Fiber t) = ENNReal.ofReal m) :
    ∃ y : Mean ↥(Fiber t), ∀ f : D → ℝ, Continuous f →
      (∫ a in Fiber t, f a ∂μ) = m * y.expect (fun x => f x.val) := by
  have hi (φ : C(↥(Fiber t), ℝ)) : Integrable (sliceExt φ) μ :=
    hm.integrable ((sliceExt_test φ.continuous).mono (subset_univ _))
  have mt := (isClopen_slice (D := D) t.val).isOpen.measurableSet
  let y : Mean ↥(Fiber t) := {
    onC := fun φ => m⁻¹ * ∫ a, sliceExt φ a ∂μ
    addC := by
      intro φ ψ
      rw [← mul_add, ← integral_add (hi φ) (hi ψ)]
      congr 2
      funext a
      by_cases h : a ∈ Fiber t <;> simp [sliceExt,h]
    smulC := by
      intro c φ
      rw [mul_left_comm c, ← integral_const_mul c]
      congr 2
      funext a
      by_cases h : a ∈ Fiber t <;> simp [sliceExt,h]
    constC := by
      intro c
      have e : sliceExt (ContinuousMap.const ↥(Fiber t) c) = (Fiber t).indicator (fun _ => c) := by
        funext a; by_cases h : a ∈ Fiber t <;> simp [sliceExt,h]
      rw [e, integral_indicator mt, setIntegral_const, measureReal_def, ht,
        ENNReal.toReal_ofReal mp.le, smul_eq_mul, inv_mul_cancel_left₀ mp.ne']
    nonnegC := fun φ hf => mul_nonneg (inv_nonneg.mpr mp.le)
      (integral_nonneg (sliceExt_nonneg φ.continuous hf).nonneg) }
  refine ⟨y, fun f cf => ?_⟩
  let φ : C(↥(Fiber t), ℝ) := ⟨_,cf.comp continuous_subtype_val⟩
  have e : sliceExt φ = (Fiber t).indicator f := by
    funext a; by_cases h : a ∈ Fiber t <;> simp [sliceExt,h,φ]
  change _ = m * y.expect φ
  rw [y.expect_coe]
  change _ = m * (m⁻¹ * _)
  rw [mul_inv_cancel_left₀ mp.ne', e, integral_indicator mt]

lemma integral_slices {c : Finset (times D)} (hf : Integrable f μ)
    (hc : ∀ x, f x ≠ 0 → tick x ∈ c) :
    (∫ a, f a ∂μ) = ∑ t ∈ c, ∫ a in Fiber t, f a ∂μ := by
  classical
  have mt (t) : MeasurableSet (Fiber (D := D) t) :=
    (isClopen_slice _).isOpen.measurableSet
  simp_rw [← integral_indicator (mt _)]
  rw [← integral_finsetSum _ (fun t _ => hf.indicator (mt t))]
  congr 1
  funext a
  by_cases ha : f a = 0
  · simp [indicator,ha]
  rw [Finset.sum_eq_single_of_mem (tick a) (hc a ha) (by
    intro t _ ht
    exact indicator_of_notMem (fun m => ht ((mem_fiber ..).mp m).symm) _)]
  exact (indicator_of_mem ((mem_fiber ..).mpr rfl) _).symm

lemma exists_realizes (hm : LocFin univ μ) (hp : 0 < p) (hq : 0 < q)
    (ht : ∀ t, μ (Fiber t) = ENNReal.ofReal (sliceMass p q t)) :
    ∃ y : SliceField D, y.Realizes p q μ := by
  choose y hy using fun t => sliceMean hm (sliceMass_pos hp hq t) (ht t)
  refine ⟨y, fun f hf => ?_⟩
  obtain ⟨c,hc⟩ := finite_ticks hf.toTestOn.compact
  have hj (x) (hx : f x ≠ 0) := hc x (subset_tsupport _ hx)
  rw [integral_slices (hm.integrable hf.toTestOn) hj, pairing_finset _ _ _ hj]
  exact Finset.sum_congr rfl fun t _ => hy _ _ hf.continuous
end Measure

section Rotation

variable (a b : D)

omit [AtPrime D] in
lemma rot_mem (t : times D) (x : D) (hx : x ∈ Fiber (t + (tick a - tick b))) :
    a⁻¹ * x * b ∈ Fiber t := by
  change time _ = _
  change time x = t.val + (time a - time b) at hx
  rw [time_mul, time_mul,time_inv,hx]
  abel

/-- Rotation corresponding to a lift change at both vertices.
The output addresses are on the new slice. -/
def rot (y : SliceField D) : SliceField D :=
  fun t => (y (t + (tick a - tick b))).map (fun x => ⟨_,rot_mem a b t _ x.property⟩)
    ((continuous_const.mul continuous_subtype_val).mul continuous_const |>.subtype_mk _)

omit [AtPrime D] in
lemma test_rot (y : SliceField D) (t : times D) (cf : Continuous f) :
    (y.rot a b).test t f =
      y.test (t + (tick a - tick b)) (fun x => f (a⁻¹*x*b)) :=
  Mean.expect_map _ _ _ (cf.comp continuous_subtype_val)

lemma continuous_rot : Continuous
    (fun p : (kerTime D × kerTime D) × SliceField D => p.2.rot (p.1.1 : D) p.1.2) := by
  apply continuous_pi
  intro t
  apply Mean.continuous_of_expect
  intro φ cf
  have h := sliceExt_test cf
  simp_rw [← test_sliceExt, test_rot _ _ _ _ h.continuous, tick_ker, sub_self, add_zero]
  unfold test
  exact Mean.continuous_expect₂ ((continuous_apply _).comp continuous_snd)
    (h.continuous.comp (by fun_prop))

lemma rot_central (ha : a ∈ Subgroup.center D) (y : SliceField D) :
    y.rot a a = y := by
  apply test_ext
  intro t f hf
  rw [test_rot a a _ _ hf.continuous, sub_self, add_zero]
  congr 1
  funext x
  rw [mul_assoc,Subgroup.mem_center_iff.mp ha x,inv_mul_cancel_left]

omit [AtPrime D] in
lemma tick_mul : tick (a * b) = tick a + tick b :=
  Subtype.ext (time_mul ..)

lemma rot_comp (c d : D) (y : SliceField D) :
    (y.rot a b).rot c d = y.rot (a*c) (b*d) := by
  apply test_ext
  intro t f hf
  have h := hf.continuous
  rw [test_rot _ _ _ _ h, test_rot a b _ _ (by fun_prop), test_rot _ _ _ _ h,
    tick_mul,tick_mul]
  congr 1
  · abel
  · funext x; simp only [mul_assoc,mul_inv_rev]

variable (D) in
def rotations : Rotations D (SliceField D) where
  rot := rot
  one := rot_central 1 (Subgroup.one_mem _)
  comp := rot_comp
  continuous := continuous_rot
  central := rot_central

omit [AtPrime D] in
lemma mass_shift (s t : ℝ) (u : times D) :
    sliceMass s t u * scale a =
      sliceMass (s * scale a) (t * scale b) (u + (tick a - tick b)) := by
  unfold sliceMass
  rw [mul_assoc, min_mul_of_nonneg _ _ (scale_pos _).le]
  congr 2
  change _ = Real.exp (u + (time a - time b)) * _
  rw [Real.exp_add, Real.exp_sub]
  unfold scale
  field_simp

omit [AtPrime D] in
lemma pairing_lift (s t : ℝ) (y : SliceField D) (cf : Continuous f) :
    (y.rot a b).pairing s t (liftTest a b f) =
      y.pairing (s * scale a) (t * scale b) f := by
  have h : Continuous (liftTest a b f) := by unfold liftTest; fun_prop
  unfold pairing
  conv_rhs => rw [← finsum_comp_equiv (Equiv.addRight (tick a - tick b))]
  apply finsum_congr
  intro u
  rw [test_rot _ _ _ _ h]
  have he : (fun x => liftTest a b f (a⁻¹*x*b)) = fun x => scale a * f x := by
    funext x
    rw [liftTest, ← mul_assoc a, mul_inv_cancel_right, mul_inv_cancel_left]
  rw [he, test, (y _).expect_const_mul, ← mul_assoc, mass_shift]
  rfl

omit [AtPrime D] in
lemma pairing_rot (s t : ℝ) (y : SliceField D) (cf : Continuous f) :
    (y.rot a b).pairing s t f =
      y.pairing (s * scale a) (t * scale b) (liftTest a⁻¹ b⁻¹ f) := by
  rw [← pairing_lift a b s t y (by unfold liftTest; fun_prop)]
  rw [liftTest_comp, inv_mul_cancel, inv_mul_cancel,liftTest_one]

end Rotation
end SliceField

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
