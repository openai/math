module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.PointTest
public import OAI.NumberTheory.Langlands.Profile.Cell
public import OAI.MeasureTheory.Langlands.MeasurePatch.Charge.Minorant
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Analysis
public import OAI.Combinatorics.Langlands.LatExpr.Value

/-!
# Global jet law reduction to cell bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open Combinatorics.Langlands

open ArithmeticIntersections Filter TimeGroup MeasureTheory.Langlands.MeasurePatch _root_.MeasureTheory
open scoped Topology

variable {R : Arith} {P : PrimePlaces R} {G : Type}
variable [TopologicalSpace G] [MeasurableSpace G]
variable {L}

/-- The cell is inside the high-band frequency interval. -/
def Inside (U : Profile.Cell G) (B : Box L) : Prop :=
  ∀ z ∈ U, z.1.toAdd ∈ B.band.region

variable {A : R.Bundle}

/-- Observable carried by a step input. -/
def Input.val : Input A G → TimeGroup G → ℝ
  | .step g => g
  | _ => fun _ => 0

theorem Input.measurable_val (a : Input A G) : Measurable a.val := by
  cases a with
  | fixed | jet => exact measurable_const
  | step g => exact g.measurable

/-- Cell value constraint on an input. -/
def Input.Mild (a : Input A G) (z : TimeGroup G) (e : LowBox L)
    (U : Profile.Cell G) : Prop :=
  ∀ y ∈ U, a.val z - e.h ≤ a.val y

/-- Scaled measure accounting for dimensions in a mask quotient. -/
def LowBox.factor (e : LowBox L) (M : ℝ) (U : Profile.Cell G)
   [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] : ℝ :=
  M * ((kappa G).real (U : Set (TimeGroup G)) * e.h)

variable [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (s : Sample P G) (γ : ReturnGerm P)
variable {ι : Type}

/-- Hypothesis needed for the local inequality step.
The cell is an arbitrary small Borel set about z with f and step values
satisfying the indicated lower bounds, and within the band. -/
def LocalEstimate (M : ℝ) (p : Jet.Port L) (f : Profile G)
    (r : LatExpr ι) (a : ι → Input A G) (c : Charge (TimeGroup G)) : Prop :=
  ∀ z : TimeGroup G, ∀ ε > 0, ∃ H > 0, ∃ S ∈ 𝓝 z,
    ∀ e : LowBox L, e.h ≤ H → Jet.Port.slot e.B ≤ p →
      ∀ U : Profile.Cell G, (U : Set (TimeGroup G)) ⊆ S → Inside U e.B →
        (∀ y ∈ U, e.B.age ≤ f y) → (∀ i, (a i).Mild z e U) →
          e.factor M U * (e.localTest s γ z r a - r.cost (fun _ => e.d * ε)) ≤
            e.h * e.B.band.upper * c.value U U.measurableSet_coe

variable [SecondCountableTopology G] [T2Space G]

variable {s γ} {p : Jet.Port L}

theorem LocalEstimate.total_le [Finite ι] (hc : Control γ A)
    {M : ℝ} (hM : 0 ≤ M) (hL : 0 < L) {w} {f} (fit : p.Fits w f)
    {r : LatExpr ι} {a : ι → Input A G} (reg : ∀ i, Probe.Regular ((a i).localProbe s γ))
    {c : Charge (TimeGroup G)}
    (h : LocalEstimate s γ M p f r a c) :
    M * total γ f r (fun i => (a i).localProbe s γ) ≤ c.value Set.univ .univ := by
  let g := density γ f r (fun i => (a i).localProbe s γ)
  have gm : Measurable g :=
    (hc.measurable_colen (fun z => mul_nonneg (f.nonneg_apply z) (scale_pos z).le)
      (f.measurable.mul continuous_scale.measurable) r reg).div continuous_scale.measurable
  unfold total
  rw [← integral_const_mul]
  refine c.integral_le_of_minorant ((hc.integrable_density f r reg).const_mul M)
    (measurable_const.mul gm)
    (measurable_id.prodMk (f.measurable.prodMk
      (Measurable.of_eval fun i => (a i).measurable_val))) ?_
  intro z t tpos lt
  have hf : 0 < f z := by
    by_contra! h0
    have k : g z ≤ 0 := (hc.density_le ..).trans
      (by rw [le_antisymm h0 (f.nonneg_apply z), zero_mul])
    exact (tpos.trans lt).not_ge (mul_nonpos_of_nonneg_of_nonpos hM k)
  obtain ⟨ε,hε,choice⟩ := choose_test s γ hc hL fit r a hf lt
  obtain ⟨H,hH,S,hS,cell⟩ := h z ε hε
  obtain ⟨e,le,less,room,nh,price⟩ := choice H hH
  obtain ⟨K,kcomp,kz⟩ := exists_compact_mem_nhds z
  let D := {v : ι → ℝ | ∀ i, (a i).val z - e.h ≤ v i}
  have dn : D ∈ 𝓝 (fun i => (a i).val z) :=
    show ∀ᶠ v in _, ∀ i, _ from eventually_all.mpr fun i =>
      (continuous_apply i).continuousAt (le_mem_nhds (sub_lt_self _ e.pos))
  refine ⟨_, prod_mem_nhds (inter_mem (inter_mem hS kz) nh)
    (prod_mem_nhds (le_mem_nhds room) dn), ?_⟩
  intro E hE _ sub
  let U : Profile.Cell G :=
    { carrier := E
      measurableSet := hE
      compact := kcomp.of_isClosed_subset isClosed_closure
        (closure_minimal (fun _ hy => (sub hy).1.1.2) kcomp.isClosed) }
  have fp : ∀ y ∈ U, e.B.age ≤ f y := fun _ hy => (sub hy).2.1
  have test := cell e le less U (fun _ hy => (sub hy).1.1.1)
    (fun y hy => (sub hy).1.2 (e.B.pos.trans_le (fp y hy))) fp
    (fun i _ hy => (sub hy).2.2 i)
  refine le_of_mul_le_mul_left ?_ (mul_pos e.pos e.B.band.upper_pos)
  set v := (kappa G).real E
  calc
    _ = v * e.h * (e.B.band.upper * t) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left price.le
        (mul_nonneg (show 0 ≤ v from measureReal_nonneg) e.pos.le)).trans ?_
      rw [← mul_assoc, mul_comm (v * e.h) M]
      exact test

omit [SecondCountableTopology G] [T2Space G] in
theorem Control.modular_total (hc : Control γ A)
    (f : Profile G) {a : ι → TimeGroup G → Probe A} (reg : ∀ i, Probe.Regular (a i)) :
    LatExpr.Modular (fun r => total γ f r a) := by
  intro r t
  dsimp only
  unfold total
  rw [← integral_add (hc.integrable_density f _ reg) (hc.integrable_density f _ reg),
      ← integral_add (hc.integrable_density f _ reg) (hc.integrable_density f _ reg)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [density,colen]
  rw [← add_div, ← add_div]
  exact congrArg (· / _) (LatExpr.modular_gap_top _ r t)

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
