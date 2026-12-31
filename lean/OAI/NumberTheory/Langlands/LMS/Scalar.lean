module

public import OAI.NumberTheory.Langlands.LMS.Disintegration.AggregateDefs
public import OAI.NumberTheory.Langlands.LMS.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import OAI.NumberTheory.Langlands.LMS.Paste
import OAI.NumberTheory.Langlands.RankedLimit
public import OAI.NumberTheory.Langlands.LMS.CenterAPI

/-!
# Scalar points

When all sample unit points are scalar, evaluation maps the unit
space isometrically to a closed additive submonoid and sublattice of L².
`d.Scalars` is the assertion every real L² variable is represented
by a unit point.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]
  {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  {A : Row C}

/-- Every point of the tensor unit is a scalar shift of zero. -/
def UnitScalar (S : LMS C) : Prop := ∀ x : S 1, x = shift 0 (rk x)

namespace Disintegration

variable (d : Disintegration S μ L)

def Scalar (f : Ω → ℝ) : Prop :=
  d.Represents (A := 1) (fun i => shift 0 (f i))

def Scalars : Prop := ∀ f, MemLp f 2 μ → d.Scalar f

theorem scalar_const (c : ℝ) : d.Scalar (fun _ => c) :=
  ((d.rel_zero 1).shift c).represents

namespace Scalar

variable {d} {f g : Ω → ℝ}

theorem congr (hf : d.Scalar f) (h : f =ᵐ[μ] g) : d.Scalar g := by
  obtain ⟨_, hx⟩ := hf
  exact (hx.congr (h.mono fun i hi => congrArg _ hi)).represents

theorem add (hf : d.Scalar f) (hg : d.Scalar g) : d.Scalar (fun i => f i + g i) := by
  obtain ⟨_, hx⟩ := hf
  obtain ⟨_, hy⟩ := hg
  refine (((hx.mul hy).act (.oneMul _)).congr (.of_forall fun i => ?_)).represents
  simp_rw [shift_mul_shift, mul_zero_zero, act_shift, act_zero]

theorem sup (hf : d.Scalar f) (hg : d.Scalar g) : d.Scalar (fun i => f i ⊔ g i) := by
  obtain ⟨_, hx⟩ := hf
  obtain ⟨_, hy⟩ := hg
  refine ((hx.sup hy).congr (.of_forall fun i => ?_)).represents
  exact ((shift_mono_right _).map_sup _ _).symm

theorem inf (hf : d.Scalar f) (hg : d.Scalar g) : d.Scalar (fun i => f i ⊓ g i) := by
  obtain ⟨_, hx⟩ := hf
  obtain ⟨_, hy⟩ := hg
  refine ((hx.inf hy).congr (.of_forall fun i => ?_)).represents
  exact ((shift_mono_right _).map_inf _ _).symm

end Scalar

variable (hL : ∀ i, UnitScalar (L i))

open BTMetric

include hL in
theorem memLp_unit_rk (x : S 1) : MemLp (fun i => rk (d.rep x i)) 2 μ := by
  have h₀ := (d.rel_rep x).integrable_dist_sq (d.rel_zero 1)
  have h₁ := (d.rel_rep x).integrable_dist_sq ((d.rel_zero 1).shift 1)
  have hm : Integrable (fun i => rk (d.rep x i)) μ := by
    apply (((h₀.add (integrable_const (1 : ℝ))).sub h₁).div_const 2).congr
    refine .of_forall fun i => ?_
    dsimp
    rw [dist_shift_right_sq, rk_zero, LMS.mass]
    ring
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine h₀.congr (.of_forall fun i => ?_)
  dsimp
  conv_lhs => rw [hL i (d.rep x i)]
  simp [dist_shift_self]

/-- The random-variable model of the unit space. -/
noncomputable def unitVar (hL : ∀ i, UnitScalar (L i)) (x : S 1) : Lp ℝ 2 μ :=
  (d.memLp_unit_rk hL x).toLp _

theorem coeFn_unitVar (x : S 1) :
    ⇑(d.unitVar hL x) =ᵐ[μ] fun i => rk (d.rep x i) :=
  (d.memLp_unit_rk hL x).coeFn_toLp

theorem rel_unitVar (x : S 1) : d.Rel x (fun i => shift 0 (d.unitVar hL x i)) := by
  filter_upwards [d.coeFn_unitVar hL x] with i hi
  rw [hi]; exact hL i _

theorem isometry_unitVar : Isometry (d.unitVar hL) := by
  refine Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm_sub, ← real_inner_self_eq_norm_sq, L2.inner_def,
    ← (d.rel_unitVar hL x).integral_dist_sq (d.rel_unitVar hL y)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (d.unitVar hL x) (d.unitVar hL y)] with i hi
  rw [hi, dist_shift_shift_self, real_inner_self_eq_norm_sq]
  simp

theorem scalar_iff_mem_range_unitVar (f : Lp ℝ 2 μ) :
    d.Scalar f ↔ f ∈ Set.range (d.unitVar hL) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, Lp.ext ((d.coeFn_unitVar hL x).trans ?_)⟩
    filter_upwards [hx] with i hi
    simp [hi, rk_shift]
  · rintro ⟨x, rfl⟩
    exact ⟨x, d.rel_unitVar hL x⟩

include hL in
theorem isClosed_scalar : IsClosed {f : Lp ℝ 2 μ | d.Scalar f} := by
  simp_rw [d.scalar_iff_mem_range_unitVar hL]
  exact (d.isometry_unitVar hL).isClosedEmbedding.isClosed_range

include hL in
theorem scalars_of_indicator
    (h : ∀ c : ℝ, ∀ e : Set Ω, MeasurableSet e → d.Scalar (e.indicator fun _ => c)) :
    d.Scalars := MemLp.induction (by norm_num) d.Scalar (fun c e he _ => h c e he)
      (fun _ _ _ _ _ hf hg => hf.add hg) (d.isClosed_scalar hL)
      (fun _ _ h _ hf => hf.congr h)

theorem scalars_iff_surjective_unitVar :
    d.Scalars ↔ Function.Surjective (d.unitVar hL) := by
  constructor
  · exact fun h f => (d.scalar_iff_mem_range_unitVar hL f).mp (h f (Lp.memLp _))
  · intro h f hf
    exact ((d.scalar_iff_mem_range_unitVar hL _).mpr (h (hf.toLp f))).congr hf.coeFn_toLp

variable {d}

theorem Rel.scalarBound {z : S 1} {g : Ω → ℝ}
    (hz : d.Rel z (fun i => BT.shift 0 (g i))) (hg : ∃ r, ∀ᵐ i ∂μ, |g i| ≤ r) :
    IsScalarBound 0 z := by
  obtain ⟨r, hr⟩ := hg
  exact ⟨r,
    (((d.rel_zero _).shift _).le_iff hz).mpr
      (hr.mono fun _ hi => shift_mono_right _ (abs_le.mp hi).1),
    (hz.le_iff ((d.rel_zero _).shift _)).mpr
      (hr.mono fun _ hi => shift_mono_right _ (abs_le.mp hi).2)⟩

end Disintegration
end OAI.NumberTheory.Langlands.LMS

end

/-!
# Pasting by scalar masks

For bounded points one can paste by shifting with scalar masks then taking
lattice operations. For unbounded points we implement the same idea as
a countable lattice squeeze.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]
  {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  {A : Row C}

namespace Disintegration

variable {d : Disintegration S μ L}

theorem Scalar.shift {φ : Ω → ℝ} (h : d.Scalar φ)
    {f : ∀ i, L i A} (hf : d.Represents f) :
    d.Represents (fun i => shift (f i) (φ i)) := by
  obtain ⟨_, hx⟩ := h
  obtain ⟨_, hy⟩ := hf
  refine (((hx.mul hy).act (.oneMul _)).congr (.of_forall fun i => ?_)).represents
  simp [shift_mul, act_shift, act_oneMul]

/-- Countable lattice squeeze. -/
theorem exists_sandwich {lo hi : ℕ → ∀ i, L i A}
    (hl : ∀ n, d.Represents (lo n)) (hu : ∀ n, d.Represents (hi n))
    (h : ∀ n m, ∀ᵐ i ∂μ, lo n i ≤ hi m i) :
    ∃ z : S A, ∀ᵐ i ∂μ, ∀ n, lo n i ≤ d.rep z i ∧ d.rep z i ≤ hi n i := by
  choose a ha using hl
  choose b hb using hu
  have hub (m : ℕ) : b m ∈ upperBounds (Set.range a) := by
    rintro _ ⟨n, rfl⟩
    exact ((ha n).le_iff (hb m)).mpr (h n m)
  let := BTMetric.rankCC (S A)
  obtain ⟨z, hz⟩ := Ranked.exists_isLUB _ (Set.range_nonempty a) ⟨_, hub 0⟩
  refine ⟨z, ae_all_iff.mpr fun n => ?_⟩
  exact (((ha n).le_iff (d.rel_rep z)).mp (hz.1 (Set.mem_range_self n))).and
    (((d.rel_rep z).le_iff (hb n)).mp (hz.2 (hub n)))

private theorem squeeze {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]
    {x y z : X} (h : ∀ n : ℕ, x ⊓ shift y n ≤ z ∧ z ≤ x ⊔ shift y (-(n : ℝ))) :
    z = x := by
  refine tendsto_nhds_unique ((tendsto_chop y z).comp tendsto_natCast_atTop_atTop)
    (((tendsto_chop y x).comp tendsto_natCast_atTop_atTop).congr' (.of_forall fun n => ?_))
  change chop y x n = chop y z n
  apply le_antisymm
  · exact sup_le_sup (le_inf (h n).1 inf_le_right) le_rfl
  · refine sup_le ?_ le_sup_right
    rw [chop, inf_comm x, inf_sup_assoc_of_le x (shift_mono_right y (neg_le_self (by positivity)))]
    exact le_inf inf_le_right (inf_le_left.trans (h n).2)

theorem Scalars.indicator (h : d.Scalars) (t : ℝ) {e : Set Ω}
    (he : NullMeasurableSet e μ) : d.Scalar (e.indicator fun _ => t) := by
  classical
  obtain ⟨E, hE, hae⟩ := he
  exact (h _ ((memLp_const t).indicator hE)).congr (by
    filter_upwards [hae] with i hi
    exact if_congr (iff_of_eq hi.symm) rfl rfl)

theorem Scalars.paste (h : d.Scalars) : d.Paste := by
  constructor
  intro A x y e _ he
  let X (t : ℝ) (i) := BT.shift (d.rep x i) (eᶜ.indicator (fun _ => t) i)
  let Y (t : ℝ) (i) := BT.shift (d.rep y i) (e.indicator (fun _ => t) i)
  have hx (t) : d.Represents (X t) :=
    (h.indicator t he.compl).shift (d.rel_rep x).represents
  have hy (t) : d.Represents (Y t) :=
    (h.indicator t he).shift (d.rel_rep y).represents
  have hl (n : ℕ) : d.Represents (fun i => X n i ⊓ Y n i) :=
    ((hx _).rel_lift.inf (hy _).rel_lift).represents
  have hu (n : ℕ) : d.Represents (fun i => X (-(n : ℝ)) i ⊔ Y (-(n : ℝ)) i) :=
    ((hx _).rel_lift.sup (hy _).rel_lift).represents
  have lh (n m : ℕ) (i) : X n i ⊓ Y n i ≤ X (-(m : ℝ)) i ⊔ Y (-(m : ℝ)) i := by
    by_cases hi : i ∈ e
    · simp [X, hi]
    · simp [Y, hi]
  obtain ⟨z, hz⟩ := exists_sandwich hl hu (fun n m => .of_forall (lh n m))
  refine ⟨z, ?_⟩
  filter_upwards [hz] with i hi
  split
  · apply squeeze (y := d.rep y i)
    simpa [X, Y, ‹i ∈ e›] using hi
  · apply squeeze (y := d.rep x i)
    simpa [X, Y, ‹i ∉ e›, inf_comm, sup_comm] using hi

theorem Paste.scalars (hp : d.Paste) (hL : ∀ i, UnitScalar (L i)) : d.Scalars := by
  classical
  refine d.scalars_of_indicator hL (fun t e he => ?_)
  obtain ⟨x, hx⟩ := hp.represents (shift (0 : S 1) t) 0 he.nullMeasurableSet
  refine ⟨x, hx.congr ?_⟩
  filter_upwards [d.rep_shift (0 : S 1) t, d.rep_zero 1] with i hi hi'
  by_cases hie : i ∈ e <;> simp [hie, hi, hi']

end Disintegration
end OAI.NumberTheory.Langlands.LMS

end

/-!
# Unit points in pure systems; L² realization and sections
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands.LMS

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]
  {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  {A : Row C}

theorem Centered.unit_eq_zero [CenterAPI.{u}] {x : S 1} (hx : S.Centered x) : x = 0 := by
  have k := cen S
  let y := S.act (.oneMul 1) (S.mul x 0)
  have hy : S.Centered y := k.act _ (k.mul hx k.zero)
  have h := k.dist_mul_sq hx k.zero k.zero hy
  have e : S.mul (0 : S 1) y = S.mul x 0 := S.act_injective (.oneMul 1) (S.act_oneMul y)
  rw [e, dist_self] at h
  exact dist_eq_zero.mp (by nlinarith)

theorem unitScalar (S : LMS C) [CenterAPI.{u}] [S.Pure] : S.UnitScalar := by
  intro x
  have h : shift x (-rk x) = 0 :=
    Centered.unit_eq_zero (Pure.centered _ (by simp [rk_shift]))
  simpa [shift_shift] using congrArg (shift · (rk x)) h

namespace Disintegration

variable (d : Disintegration S μ L) (hL : ∀ i, (L i).UnitScalar)

theorem le_iff_unitVar (x y : S 1) :
    x ≤ y ↔ ⇑(d.unitVar hL x) ≤ᵐ[μ] d.unitVar hL y := by
  rw [(d.rel_unitVar hL x).le_iff (d.rel_unitVar hL y)]
  refine eventually_congr (.of_forall fun i => ⟨fun h => ?_, fun h => shift_mono_right _ h⟩)
  simpa [rk_shift] using rk_mono h

theorem unitVar_mul (x y : S 1) :
    d.unitVar hL (S.act (.oneMul _) (S.mul x y)) = d.unitVar hL x + d.unitVar hL y := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (d.unitVar hL x) (d.unitVar hL y), d.coeFn_unitVar hL x,
    d.coeFn_unitVar hL y, d.coeFn_unitVar hL (S.act (.oneMul _) (S.mul x y)),
    d.rep_act (.oneMul _) (S.mul x y), d.rep_mul x y] with i h hx hy hm ha he
  rw [h, Pi.add_apply, hx, hy, hm, ha, he, rk_act, rk_mul]

end Disintegration

namespace Sections

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] [μ.IsOpenPosMeasure]

/-- Continuous scalar realization, exactly at all samples. -/
theorem exists_scalar (s : Sections S μ L) (hL : ∀ i, (L i).UnitScalar)
    (hp : s.Paste) (hs : s.AllBounded) {f : Ω → ℝ} (hf : Continuous f) :
    ∃ x : S 1, IsScalarBound 0 x ∧ ∀ i, s.rep x i = shift 0 (f i) := by
  obtain ⟨r, hr⟩ := isCompact_univ.bddAbove_image hf.norm.continuousOn
  have hb : ∀ᵐ i ∂μ, ‖f i‖ ≤ r := .of_forall fun i => hr ⟨i, Set.mem_univ _, rfl⟩
  obtain ⟨x, hx⟩ := hp.scalars hL f (.of_bound hf.aestronglyMeasurable r hb)
  have hxb := hx.scalarBound ⟨r, hb⟩
  have he : (fun i => rk (s.rep x i)) = f :=
    Measure.eq_of_ae_eq (hx.mono fun i hi => by simp [hi, rk_shift])
      (s.continuous_rk (hs hxb)) hf
  exact ⟨x, hxb, fun i => by rw [← he]; exact hL i _⟩

end Sections
end OAI.NumberTheory.Langlands.LMS

end
