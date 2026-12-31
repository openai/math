module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Pearl
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.TailLamp

/-!
# Field measures
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]


open Reactor MeasureTheory
namespace Camera

open Combinatorics.Langlands

variable (a : Camera U Λ H)

abbrev scorecard (w c) := ∀ i, a.fields w c i
variable {a} {c : Col}

def portion {i} (x : a.fields w c i) (f : LeafBox Λ w → ℝ) :=
  ∑ j, rk (x j) * f (a.placard w c i j)

lemma portion_top {i} (f) :
    portion (⊤ : a.fields w c i) f = Fintype.card c.pos * a.avg w i (f ∘ a.label w i) :=
  a.across w c i f

lemma portion_cap (x : a.scorecard w c) {f : LeafBox Λ w → ℝ} (s : ∀ z, 0 ≤ f z)
    (h : a.Float w (fun i k => f (a.label w i k))) :
    ∃ b, ∀ᶠ i in U.f, portion (x i) f ≤ b := by
  obtain ⟨b,h⟩ := h
  refine ⟨Fintype.card c.pos * b, h.mono fun i k =>
    le_trans ?_ ((portion_top (a := a) (c := c) (i := i) f).trans_le
      (mul_le_mul_of_nonneg_left k (by positivity)))⟩
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (rk_mono le_top) (s _)

open Classical in
def screenSet (a : Camera U Λ H) (w c i) (s : Set (LeafBox Λ w)) : a.fields w c i :=
  fun j => if a.placard w c i j ∈ s then ⊤ else ⊥

variable [MeasurableSpace Λ]

def dry {i} (x : a.fields w c i) : FiniteMeasure (LeafBox Λ w) where
  val := ∑ j, (rk (x j)).toNNReal • Measure.dirac (a.placard w c i j)
  property := by infer_instance

lemma dry_eq {i} (x : a.fields w c i) :
    (dry x).toMeasure = ∑ j, (rk (x j)).toNNReal • Measure.dirac (a.placard w c i j) := rfl

lemma dry_apply {i} (x : a.fields w c i) {s} (h : MeasurableSet s) :
    (dry x).toMeasure s = ENNReal.ofReal (rk (x ⊓ a.screenSet w c i s)) := by
  classical
  rw [dry_eq]
  rw [rk_pi, ENNReal.ofReal_sum_of_nonneg (fun _ _ => rk_nonneg _)]
  rw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.smul_apply,Measure.dirac_apply' _ h,Pi.inf_apply,screenSet]
  split <;> rename_i e <;> simp [e,ENNReal.smul_def]
  rfl

def gauge (a : Camera U Λ H) (w c i) : Meter (a.fields w c i) (LeafBox Λ w) :=
  Meter.ofCell (a.screenSet w c i) (dry (⊤ : a.fields w c i))
    (funext fun _ => ite_eq_right (by simp)) (funext fun _ => ite_eq_left (by simp))
    (by intros; funext j; simp only [Pi.inf_apply,screenSet,Set.mem_inter_iff]; split_ifs <;> simp_all)
    (by intros; funext j; simp only [Pi.sup_apply,screenSet,Set.mem_union]; split_ifs <;> simp_all)
    (fun h => by rw [dry_apply _ h]; simp)

lemma gauge_cell {i} {s} (h : MeasurableSet s) :
    (a.gauge w c i).cell s = a.screenSet w c i s := Meter.cell_ofCell h

lemma gauge_splits {i} (x : a.fields w c i) : (a.gauge w c i).Splits x := by
  intro s h
  rw [gauge_cell h,gauge_cell h.compl]
  funext j
  simp only [Pi.sup_apply,Pi.inf_apply,screenSet,Set.mem_compl_iff]
  split_ifs <;> simp
  rename_i n e; exact False.elim (e n)

variable [MeasurableSingletonClass Λ]

lemma dry_integrable {i} (x : a.fields w c i) (f : LeafBox Λ w → ℝ) :
    Integrable f (dry x) := by
  rw [dry_eq,integrable_finsetSum_measure]
  exact fun _ _ => (integrable_dirac (by simp)).smul_measure_nnreal

lemma dry_portion {i} (x : a.fields w c i) (f : LeafBox Λ w → ℝ) :
    ∫ z, f z ∂(dry x) = portion x f := by
  have b := dry_integrable x f
  rw [dry_eq] at *
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp b)]
  simp only [integral_smul_nnreal_measure,integral_dirac, NNReal.smul_def,
    Real.coe_toNNReal _ (rk_nonneg _),smul_eq_mul,portion]

lemma dry_bound (x : a.scorecard w c) {f : LeafBox Λ w → ℝ} (s : ∀ z, 0 ≤ f z)
    (h : a.Float w (fun i k => f (a.label w i k))) :
    TailLamp.Bound U (fun i => dry (x i)) f :=
  TailLamp.bound ((portion_cap x s h).imp fun _ g => g.mono fun _ e =>
    ⟨dry_integrable ..,(dry_portion ..).trans_le e⟩)

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
