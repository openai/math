module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
public import OAI.NumberTheory.Langlands.CompactBasic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Gauge group preserving the marker space. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

instance : CompleteSpace d.V := FiniteDimensional.complete ℂ d.V
abbrev Op := d.V →L[ℂ] d.V
abbrev FullGauge := unitary d.Op

abbrev sphere := range d.c.u

/-- Gauge transformations preserving the marker range. -/
def gaugeGroup : Subgroup d.FullGauge where
  carrier := {g | MapsTo g.val d.sphere d.sphere ∧ MapsTo (g⁻¹).val d.sphere d.sphere}
  one_mem' := ⟨mapsTo_id _, by rw [inv_one]; exact mapsTo_id _⟩
  mul_mem' a b := ⟨a.1.comp b.1, by rw [mul_inv_rev]; exact b.2.comp a.2⟩
  inv_mem' a := ⟨a.2,by rw [inv_inv]; exact a.1⟩

def Gauge : Type := d.gaugeGroup

instance : Group d.Gauge := by unfold Gauge; infer_instance
instance : MetricSpace d.Gauge := by unfold Gauge; infer_instance
instance : MeasurableSpace d.Gauge := _root_.borel _
instance : BorelSpace d.Gauge := ⟨rfl⟩

def gaugeRep : d.Gauge →* (d.V ≃ₗᵢ[ℂ] d.V) :=
  Unitary.linearIsometryEquiv.toMonoidHom.comp d.gaugeGroup.subtype

theorem gaugeRep_apply (g : d.Gauge) (v) : d.gaugeRep g v = g.val.val v := rfl

theorem gaugeRep_maps (g : d.Gauge) : MapsTo (d.gaugeRep g) d.sphere d.sphere :=
  g.prop.1

theorem gaugeRep_continuous (v) : Continuous (fun g => d.gaugeRep g v) := by
  simp only [gaugeRep_apply]
  fun_prop

def turn (g : d.Gauge) (x : d.M) : d.M :=
  (d.gaugeRep_maps g (mem_range_self x)).choose

theorem turn_u (g : d.Gauge) (x : d.M) :
    d.c.u (d.turn g x) = d.gaugeRep g (d.c.u x) :=
  (d.gaugeRep_maps g (mem_range_self x)).choose_spec

@[simp] theorem turn_one (x) : d.turn 1 x = x :=
  d.v.injective (by rw [turn_u,map_one]; rfl)

theorem turn_mul (a b : d.Gauge) (x) : d.turn (a*b) x = d.turn a (d.turn b x) :=
  d.v.injective (by rw [turn_u,turn_u,turn_u,map_mul]; rfl)

@[simp] theorem turn_inv (a : d.Gauge) (x) : d.turn a⁻¹ (d.turn a x) = x := by
  rw [← d.turn_mul, inv_mul_cancel, turn_one]

@[simp] theorem turn_inv' (a : d.Gauge) (x) : d.turn a (d.turn a⁻¹ x) = x := by
  rw [← d.turn_mul, mul_inv_cancel, turn_one]

theorem turn_K (a : d.Gauge) (x y) : d.K (d.turn a x) (d.turn a y) = d.K x y := by
  unfold K Pulse.K
  rw [turn_u, turn_u]
  exact LinearIsometryEquiv.inner_map_map ..

theorem turn_cont : Continuous (fun p : d.Gauge × d.M => d.turn p.1 p.2) := by
  rw [(d.v.continuous.isClosedEmbedding d.v.injective).isEmbedding.continuous_iff]
  simp only [Function.comp_def, turn_u, gaugeRep_apply]
  exact (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
    (d.v.continuous.comp continuous_snd)

theorem sphere_closed : IsClosed d.sphere :=
  (isCompact_range d.v.continuous).isClosed

theorem gaugeGroup_closed : IsClosed (d.gaugeGroup : Set d.FullGauge) := by
  let S := {g : d.FullGauge | MapsTo g.val d.sphere d.sphere}
  have c : IsClosed S := by
    simp only [S, MapsTo, ofPred_forall]
    refine isClosed_iInter (fun x => isClosed_iInter fun _ => ?_)
    exact d.sphere_closed.preimage (continuous_subtype_val.clm_apply continuous_const)
  exact c.inter (c.preimage continuous_inv)

theorem op_ext {f g : d.Op}
    (h : ∀ x, f (d.c.u x) = g (d.c.u x)) : f = g :=
  ContinuousLinearMap.ext_on
    (show Dense (Submodule.span ℂ (range d.c.u) : Set d.V) from by rw [d.v.span]; simp)
    (by rintro _ ⟨x,rfl⟩; exact h x)

theorem gauge_ext {a b : d.Gauge}
    (h : ∀ x, d.turn a x = d.turn b x) : a = b := by
  refine Subtype.ext (Subtype.ext (d.op_ext fun x => ?_))
  rw [← d.gaugeRep_apply, ← d.gaugeRep_apply, ← d.turn_u, ← d.turn_u, h]

private theorem compact_full : CompactSpace d.FullGauge := by
  have := FiniteDimensional.proper ℂ d.Op
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : d.Op) 1).of_isClosed_subset isClosed_unitary ?_
  intro g hg
  rw [Metric.mem_closedBall, dist_zero_right]
  apply g.opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  exact ((Unitary.linearIsometryEquiv ⟨g,hg⟩).norm_map x).le

private theorem lie_full : IsLie d.FullGauge := by
  refine ⟨Metric.ball 1 (1/2), Metric.ball_mem_nhds _ (by norm_num), ?_⟩
  intro H small
  let f : H → ℝ := fun g => ‖g.val.val - 1‖
  let r := ⨆ g, f g
  have b (g) : f g ≤ 1/2 := by
    rw [show f g = dist g.val 1 from (dist_eq_norm_sub g.val.val 1).symm]
    exact (Metric.mem_ball.mp (small g.prop)).le
  have fr (g) : f g ≤ r := le_ciSup (show BddAbove (range f) from
    ⟨_, forall_mem_range.mpr b⟩) g
  have bound : r ≤ 3 * r / 4 := by
    apply ciSup_le
    intro g
    let x := g.val.val
    have hx : ‖x*x-1‖ ≤ r := fr (g*g)
    have e : (x*x-1) - (x-1)*(x-1) = (x-1)+(x-1) := by
      rw [sub_mul, mul_sub, mul_one, one_mul]; abel
    have h := (norm_sub_le (x*x-1) ((x-1)*(x-1))).trans
      (add_le_add hx ((norm_mul_le _ _).trans
        (mul_le_mul (b g) (fr g) (norm_nonneg _) (by norm_num))))
    rw [e,← two_smul ℂ,norm_smul,Complex.norm_ofNat] at h
    change 2 * f g ≤ _ at h
    linarith
  have r0 : r ≤ 0 := by linarith
  exact H.eq_bot_iff_forall.mpr fun g hg =>
    Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp ((fr ⟨g,hg⟩).trans r0)))

instance : IsCompactLie d.Gauge := by
  have := d.compact_full
  have := d.lie_full
  have : CompactSpace d.gaugeGroup := isCompact_iff_compactSpace.mp d.gaugeGroup_closed.isCompact
  exact IsLie.isCompactLie d.gaugeGroup

open scoped InnerProductSpace

def beads : ℕ → d.M :=
  haveI : Nonempty d.M := MeasureTheory.nonempty_of_isProbabilityMeasure d.σ
  TopologicalSpace.denseSeq _

theorem beads_dense : DenseRange d.beads :=
  haveI : Nonempty d.M := MeasureTheory.nonempty_of_isProbabilityMeasure d.σ
  TopologicalSpace.denseRange_denseSeq _

theorem gauge_beads_ext {a b : d.Gauge}
    (h : ∀ i, d.turn a (d.beads i) = d.turn b (d.beads i)) : a = b :=
  d.gauge_ext (d.beads_dense.induction_on ·
    (isClosed_eq (d.turn_cont.comp (continuous_const.prodMk continuous_id))
      (d.turn_cont.comp (continuous_const.prodMk continuous_id))) h)

theorem beads_inner_ext {x y : d.V}
    (h : ∀ i, ⟪x, d.c.u (d.beads i)⟫_ℂ = ⟪y, d.c.u (d.beads i)⟫_ℂ) : x = y := by
  have hu (m) : ⟪x, d.c.u m⟫_ℂ = ⟪y, d.c.u m⟫_ℂ :=
    d.beads_dense.induction_on m
      (isClosed_eq (continuous_const.inner d.v.continuous)
        (continuous_const.inner d.v.continuous)) h
  have all (v : d.V) : ⟪x,v⟫_ℂ = ⟪y,v⟫_ℂ := by
    have hv : v ∈ Submodule.span ℂ (range d.c.u) := by rw [d.v.span]; trivial
    induction hv using Submodule.span_induction with
    | mem _ e => obtain ⟨m,rfl⟩ := e; exact hu _
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_right, inner_add_right, ha,hb]
    | smul _ _ _ ha => rw [inner_smul_right, inner_smul_right, ha]
  apply sub_eq_zero.mp
  rw [← @inner_self_eq_zero ℂ, inner_sub_left, all, sub_self]

theorem beads_span : Submodule.span ℂ (range (d.c.u ∘ d.beads)) = ⊤ := by
  refine top_unique (d.v.span.ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨m,rfl⟩
  refine d.beads_dense.induction_on m ?_ (fun i => Submodule.subset_span ⟨i,rfl⟩)
  exact (Submodule.closed_of_finiteDimensional _).preimage d.v.continuous

/-- Linearity from the transpose identity, tested on dense subsets. -/
private theorem transpose_op (x y : ℕ → d.M)
    (h : ∀ i j, d.K (x i) (d.beads j) = d.K (d.beads i) (y j)) :
    ∃ f : d.Op,
      (∀ i, f (d.c.u (d.beads i)) = d.c.u (x i)) ∧
      (∀ j, star f (d.c.u (d.beads j)) = d.c.u (y j)) := by
  have extn (v : d.V) :
      ∃ u : d.V, ∀ j, ⟪u,d.c.u (d.beads j)⟫_ℂ = ⟪v,d.c.u (y j)⟫_ℂ := by
    have hv : v ∈ Submodule.span ℂ (range (d.c.u ∘ d.beads)) := by rw [d.beads_span]; trivial
    induction hv using Submodule.span_induction with
    | mem _ e =>
      obtain ⟨i,rfl⟩ := e
      exact ⟨_,h i⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨a,p⟩ := ha
      obtain ⟨b,q⟩ := hb
      exact ⟨a+b, fun _ => by rw [inner_add_left, inner_add_left, p, q]⟩
    | smul c _ _ ha =>
      obtain ⟨a,p⟩ := ha
      exact ⟨c • a, fun _ => by rw [inner_smul_left, inner_smul_left,p]⟩
  choose g hg using extn
  let f : d.Op := LinearMap.toContinuousLinearMap
    { toFun := g
      map_add' := fun _ _ => d.beads_inner_ext fun i => by
        rw [hg, inner_add_left, inner_add_left,hg,hg]
      map_smul' := fun _ _ => d.beads_inner_ext fun i => by
        rw [hg, inner_smul_left, inner_smul_left,hg]; rfl }
  have hg (v j) : ⟪f v, d.c.u (d.beads j)⟫_ℂ = ⟪v,d.c.u (y j)⟫_ℂ := hg v j
  refine ⟨f, fun i => d.beads_inner_ext fun j => (hg _ _).trans (h i j).symm, ?_⟩
  intro j
  apply d.beads_inner_ext
  intro i
  rw [← inner_conj_symm, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, hg, inner_conj_symm]

private theorem beads_maps {f : d.Op} {x : ℕ → d.M}
    (h : ∀ i, f (d.c.u (d.beads i)) = d.c.u (x i)) : MapsTo f d.sphere d.sphere := by
  rintro _ ⟨m,rfl⟩
  exact d.beads_dense.induction_on m
    (d.sphere_closed.preimage (f.continuous.comp d.v.continuous))
    fun i => ⟨x i,(h i).symm⟩

private theorem unitary_side (f : d.Op)
    (a : MapsTo f d.sphere d.sphere) (b : MapsTo (star f : d.Op) d.sphere d.sphere) :
    star f * f = 1 := by
  have n {x} (hx : x ∈ d.sphere) : ‖x‖ = 1 := by
    obtain ⟨x,rfl⟩ := hx; exact d.v.norm _
  apply d.op_ext
  intro m
  have hx := mem_range_self (f := d.c.u) m
  change star f (f (d.c.u m)) = d.c.u m
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  rw [@norm_sub_sq ℂ,n (b (a hx)), n hx,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq, n (a hx)]
  norm_num

/-- Reconstruction from transpose coefficients on a dense set. -/
theorem gauge_of_beads (x y : ℕ → d.M)
    (h : ∀ i j, d.K (x i) (d.beads j) = d.K (d.beads i) (y j)) :
    ∃ g : d.Gauge, ∀ i, d.turn g (d.beads i) = x i := by
  obtain ⟨f,h1,h2⟩ := d.transpose_op x y h
  have a := d.beads_maps h1
  have b := d.beads_maps h2
  have k := d.unitary_side _ b (by rwa [star_star])
  rw [star_star] at k
  refine ⟨⟨⟨f,d.unitary_side f a b,k⟩, a,b⟩, ?_⟩
  intro i
  apply d.v.injective
  erw [turn_u]
  exact h1 i

def word (g : d.Gauge) (i : ℕ) := d.turn g (d.beads i)

theorem word_emb : Topology.IsClosedEmbedding d.word :=
  (continuous_pi fun _ => d.turn_cont.comp
    (continuous_id.prodMk continuous_const)).isClosedEmbedding
    (fun _ _ h => d.gauge_beads_ext (congrFun h))

def decoder : (ℕ → d.M) → d.Gauge := d.word_emb.measurableEmbedding.invFun

theorem decode_word : Function.LeftInverse d.decoder d.word :=
  d.word_emb.measurableEmbedding.leftInverse_invFun

theorem decoder_meas : Measurable d.decoder :=
  d.word_emb.measurableEmbedding.measurable_invFun

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
