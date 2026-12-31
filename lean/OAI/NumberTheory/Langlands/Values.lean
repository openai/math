module

import OAI.NumberTheory.Langlands.Degree.HN
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.UpperAPI
public import OAI.NumberTheory.Langlands.Degree.CapacityRecovery

/-!
# Charged optimal value & degree translation
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Sample

variable {G : Type} [TopologicalSpace G] [Group G] {R : Arith} {P : PrimePlaces R}
  {s : Sample P G} {A : R.Bundle} {J : CutTilt A.Cut}

def rate (z : TimeGroup G) : NNReal := ⟨scale z, (scale_pos z).le⟩

lemma actTilt_cons (z : TimeGroup G) (p : NNReal × A.Cut) :
    s.actTilt A z (p::J) = (rate z * p.1, s.act A z p.2) :: s.actTilt A z J := rfl

lemma actTilt_nil (z : TimeGroup G) : s.actTilt A z [] = [] := rfl

variable [IsTopologicalGroup G]

lemma actTilt_uses (hJ : J.Uses (s.Core A)) (z : TimeGroup G) :
    (s.actTilt A z J).Uses (s.Core A) := by
  erw [actTilt, CutTilt.uses_rescale, CutTilt.uses_refMap]
  exact hJ.mono (fun _ hx => hx.act_core _)

lemma Action.actTilt_mul (hs : s.Action) (hJ : J.Uses (s.Core A)) (z y : TimeGroup G) :
    s.actTilt A (z * y) J = s.actTilt A y (s.actTilt A z J) := by
  induction J with
  | nil => rfl
  | cons p J ih =>
    rw [CutTilt.uses_cons] at hJ
    have he : rate (z*y) = rate y * rate z := by ext; exact (scale_mul ..).trans (mul_comm ..)
    simp only [actTilt_cons, hs.act_mul hJ.1, he, ih hJ.2, mul_assoc]

end Sample

namespace KernelSource.Good

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
  {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
  [UpperAPI] [CoreAPI] [SuccessiveAPI] [GermExactAPI]
  {k : KernelSource R G} (hk : k.Good s m)
  {A : R.Bundle} {J : CutTilt A.Cut}
include hk

/-- Compare upper at identity to lower after translation. -/
lemma value_le (ha : A.Neutral) (hJ : J.Uses (s.Core A)) (z : TimeGroup G) (v : ℝ) :
    (A.degree + (s.actTilt A z J).charges).capacity ⊤ (scale z * v) ≤
      scale z * (A.degree + J.charges).capacity ⊤ v := by
  have hz := scale_pos z
  rcases le_total v 0 with h|h
  · rw [ha.capacity_zero _ _ (mul_nonpos_of_nonneg_of_nonpos hz.le h),
      ha.capacity_zero _ _ h,mul_zero]
  rw [← div_le_iff₀' hz,Degree.capacity_top]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hp : 0 < ε/4 := by positivity
  obtain ⟨q,hq,he,hs,_⟩ := (Sample.small_err ha hk.sample hk.sample.action).subdivide_small hJ
    univ_mem A.rank hp
  obtain ⟨p,rfl,hu⟩ := hk.upper ha h q (hq.valid hJ) hp
  have hl := hk.lower_translated ha h p (hq.valid hJ) z
  rw [← div_le_iff₀' hz] at hl
  have ht : (s.actTilt A z p.trial.tilt).charges = (s.actTilt A z J).charges := by
    erw [Sample.actTilt, Sample.actTilt, CutTilt.charges_rescale, CutTilt.charges_rescale,
      hq.charges_refMap]
  rw [← ht]
  refine hl.trans ?_
  rw [Degree.capacity_top, ← hq.charges]
  unfold FiniteTest.Trial.value at hu
  linarith only [he,hs,hu]

lemma value_eq (ha : A.Neutral) (hJ : J.Uses (s.Core A)) (z : TimeGroup G) (v : ℝ) :
    (A.degree + (s.actTilt A z J).charges).capacity ⊤ (scale z * v) =
      scale z * (A.degree + J.charges).capacity ⊤ v := by
  apply (hk.value_le ha hJ ..).antisymm
  have h := hk.value_le ha (Sample.actTilt_uses hJ z) z⁻¹ (scale z*v)
  rw [← hk.sample.action.actTilt_mul hJ,mul_inv_cancel,Sample.actTilt_one hJ,
    scale_inv,inv_mul_cancel_left₀ (scale_pos _).ne'] at h
  exact (le_inv_mul_iff₀ (scale_pos z)).mp h

lemma value_penalize (hJ : J.Uses (s.Core A)) {X : A.Cut} (hx : s.Core A X)
    (b : NNReal) (z : TimeGroup G) (v : ℝ) :
    ((A.degree + (s.actTilt A z J).charges).penalize (s.act A z X)
      (Sample.rate z * b)).capacity ⊤ (scale z * v) =
      scale z * ((A.degree + J.charges).penalize X b).capacity ⊤ v := by
  have h := hk.value_eq hx.neutral (J := ((b,X)::J)) (by rw [CutTilt.uses_cons]; exact ⟨hx,hJ⟩) z v
  rw [Sample.actTilt_cons,CutTilt.charges_cons,CutTilt.charges_cons] at h
  simpa only [Degree.penalize,add_assoc, add_left_comm, add_comm] using h

lemma capacity_translate (hJ : J.Uses (s.Core A)) {X : A.Cut} (hx : s.Core A X)
    (z : TimeGroup G) (v : ℝ) :
    (A.degree + (s.actTilt A z J).charges).capacity (s.act A z X) (scale z * v) =
      scale z * (A.degree + J.charges).capacity X v := by
  have ht : Tendsto (fun b => Sample.rate z * b) atTop atTop :=
    Tendsto.const_mul_atTop (NNReal.coe_pos.mp (scale_pos _)) tendsto_id
  apply tendsto_nhds_unique ((Degree.tendsto_capacity_penalize_top ..).comp ht)
  exact ((Degree.tendsto_capacity_penalize_top ..).const_mul _).congr
    (fun b => (hk.value_penalize hJ hx b z v).symm)

lemma capacity_translate_empty {X : A.Cut} (hx : s.Core A X) (z : TimeGroup G) (v : ℝ) :
    A.degree.capacity (s.act A z X) (scale z * v) = scale z * A.degree.capacity X v := by
  simpa [Sample.actTilt_nil] using hk.capacity_translate (J := []) (by simp) hx z v

lemma d_translate {X : A.Cut} (hx : s.Core A X) (z : TimeGroup G) :
    A.d (s.act A z X) = (↑(scale z) : EReal) * A.d X := by
  apply tendsto_nhds_unique ((A.degree.tendsto_capacity_sub _).comp
    (Tendsto.const_mul_atTop (scale_pos z) tendsto_id))
  apply (EReal.Tendsto.const_mul (A.degree.tendsto_capacity_sub X)
    (.inl (by simp)) (.inl (by simp))).congr
  intro v
  dsimp only [Function.comp_apply,id]
  rw [← EReal.coe_mul,hk.capacity_translate_empty hx,hk.sample.action.rk_act hx,
    mul_sub,mul_assoc]

end KernelSource.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace OAI.NumberTheory.Langlands.Degree

open Filter
open scoped Topology RankMetric

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  (D : Degree L)

/-- Last optimizer. -/
def mark (v : ℝ) : L := D.hn.ge (-v)

lemma reward_mark (v : ℝ) :
    D.reward v (D.mark v) = ↑(D.capacity ⊤ v) := by
  rw [mark,reward_eq_net,net_hn_ge,capacity_top]

lemma capacity_mark (v w : ℝ) :
    D.capacity ⊤ v + (w-v)*rk (D.mark v) ≤ D.capacity ⊤ w := by
  rw [← EReal.coe_le_coe_iff,EReal.coe_add, ← D.reward_mark,
    ← D.reward_shift]
  exact D.reward_le_capacity w le_top

lemma secant (v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      D.capacity ⊤ (v+h) ≤ D.capacity ⊤ v + h * (rk (D.mark v) + ε) := by
  have ht : Tendsto (fun h => -(v+h)) (𝓝[>] (0 : ℝ)) (𝓝[<] (-v)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      apply tendsto_nhdsWithin_of_tendsto_nhds; simpa using
        ((tendsto_id (x := 𝓝 (0 : ℝ))).const_add v).neg,
      mem_of_superset self_mem_nhdsWithin (fun _ h => neg_lt_neg (lt_add_of_pos_right v h))⟩
  let := Ranked.metricSpace L
  have ht' : Tendsto (fun h => rk (D.mark (v+h))) (𝓝[>] (0 : ℝ)) (𝓝 (rk (D.mark v))) :=
    continuous_rk.tendsto _ |>.comp ((D.hn.tendsto_ge_left _).comp ht)
  have hp : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  filter_upwards [ht'.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε)),hp] with h hr hp
  linarith only [mul_le_mul_of_nonneg_left hr hp.le,D.capacity_mark (v+h) v]

/-- Probe incidence with mark by an additional tiny bonus. -/
lemma probe (v : ℝ) (X : L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ b : NNReal, (b : ℝ) = h →
      |((D.penalize X b).capacity ⊤ (v+h) - D.capacity ⊤ v) / h - rk (D.mark v ⊓ X)| ≤ ε := by
  have hp : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  filter_upwards [D.secant v hε,hp] with h hs hp b hb
  subst h
  obtain ⟨hl,hu⟩ := D.capacity_probe ⊤ v le_top (D.reward_mark v) X b
  rw [gap] at hu
  have hlow : rk (D.mark v ⊓ X) ≤
      ((D.penalize X b).capacity ⊤ (v+b) - D.capacity ⊤ v) / b :=
    (le_div_iff₀' hp).mpr (by linarith only [hl])
  rw [abs_of_nonneg (sub_nonneg.mpr hlow),sub_le_iff_le_add,div_le_iff₀' hp]
  linarith only [hu,hs]

lemma tiny_scale {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x => s*x) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds (by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul s),
    mem_of_superset self_mem_nhdsWithin (fun _ h => mul_pos hs h)⟩

lemma probe_eq (E : Degree L) (X Y : L) {s : NNReal} (hs : 0 < (s : ℝ))
    (he : ∀ v, E.capacity ⊤ (s*v) = s * D.capacity ⊤ v)
    (hp : ∀ b v, (E.penalize Y (s*b)).capacity ⊤ (s*v) =
      s * (D.penalize X b).capacity ⊤ v)
    (v : ℝ) :
    rk (E.mark (s*v) ⊓ Y) = rk (D.mark v ⊓ X) := by
  apply sub_eq_zero.mp
  rw [← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add (fun ε hε => ?_)) (abs_nonneg _)
  have ht := (tiny_scale hs).eventually (E.probe (s*v) Y (half_pos hε))
  have hh : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,hd,ht⟩ := (hh.and ((D.probe v X (half_pos hε)).and ht)).exists
  let b : NNReal := ⟨h,hh.le⟩
  specialize ht (s*b) (NNReal.coe_mul ..)
  rw [← mul_add,hp,he,← mul_sub,mul_div_mul_left _ _ hs.ne'] at ht
  rw [zero_add, ← add_halves ε]
  exact (abs_sub_le ..).trans (add_le_add (abs_sub_comm .. |>.trans_le ht) (hd b rfl))

end OAI.NumberTheory.Langlands.Degree

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good

open TimeGroup Filter
open scoped Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
  {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
  [UpperAPI] [CoreAPI] [SuccessiveAPI] [GermExactAPI]
  {k : KernelSource R G} (hk : k.Good s m)
  {A : R.Bundle} {J : CutTilt A.Cut}
include hk

lemma mark_incidence (hJ : J.Uses (s.Core A)) {X : A.Cut} (hx : s.Core A X)
    (z : TimeGroup G) (v : ℝ) :
    rk ((A.degree + (s.actTilt A z J).charges).mark (scale z * v) ⊓ s.act A z X) =
      rk ((A.degree + J.charges).mark v ⊓ X) :=
  Degree.probe_eq _ _ _ _ (s := Sample.rate z) (scale_pos _)
    (hk.value_eq hx.neutral hJ z) (fun b v => hk.value_penalize hJ hx b z v) v

lemma mark_rk (ha : A.Neutral) (hJ : J.Uses (s.Core A)) (z : TimeGroup G) (v : ℝ) :
    rk ((A.degree + (s.actTilt A z J).charges).mark (scale z * v)) =
      rk ((A.degree + J.charges).mark v) := by
  simpa [hk.sample.action.act_top ha] using hk.mark_incidence hJ (hk.sample.action.core_top ha) z v

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good
