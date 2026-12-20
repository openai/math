module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Interface
public import OAI.NumberTheory.ShaFiniteness.Thermal.Core

/-!
## Finite expectation notation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal

structure Read (Ω : Type*) where
  weight : Ω → ℝ
  pos : ∀ x, 0 ≤ weight x

namespace Read
open MeasureTheory Filter
open scoped BigOperators Topology

variable {Ω : Type*} [Fintype Ω] (r : Read Ω)

def run (f : Ω → ℝ) := ∑ x, r.weight x * f x

instance : CoeFun (Read Ω) (fun _ => (Ω → ℝ) → ℝ) := ⟨run⟩

lemma mono {f g} (h : ∀ x, f x ≤ g x) : r f ≤ r g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (r.pos x)

lemma congr {f g} (h : ∀ x, f x = g x) : r f = r g := congrArg r.run (funext h)

lemma zero : r (fun _ => 0) = 0 := by simp [run]

lemma nn {f} (h : ∀ x, 0 ≤ f x) : 0 ≤ r f := r.zero ▸ r.mono h

lemma add (f g) : r (fun x => f x + g x) = r f + r g := by
  simp [run, mul_add, Finset.sum_add_distrib]

lemma sub (f g) : r (fun x => f x - g x) = r f - r g := by
  simp [run, mul_sub, Finset.sum_sub_distrib]

lemma mul (c : ℝ) (f) : r (fun x => c * f x) = c * r f := by
  simp only [run, mul_left_comm _ c, Finset.mul_sum]

lemma div (f) (c : ℝ) : r (fun x => f x / c) = r f / c := by
  simp only [run, ← mul_div_assoc, Finset.sum_div]

lemma sum {ι : Type*} [Fintype ι] (f : ι → Ω → ℝ) :
    r (fun x => ∑ i, f i x) = ∑ i, r (f i) := by
  simp only [run, Finset.mul_sum]; rw [Finset.sum_comm]

lemma limit {B : Type*} {u : Filter B} {f : B → Ω → ℝ} {a : Ω → ℝ}
    (h : ∀ x, Tendsto (fun b => f b x) u (𝓝 (a x))) :
    Tendsto (fun b => r (f b)) u (𝓝 (r a)) :=
  tendsto_finsetSum _ fun x _ => (h x).const_mul _

lemma continuous {B : Type*} [TopologicalSpace B] {f : B → Ω → ℝ}
    (h : ∀ x, Continuous fun b => f b x) :
    Continuous fun b => r (f b) :=
  continuous_iff_continuousAt.mpr fun _ => r.limit fun x => (h x).continuousAt

lemma integrable {f : ℝ → Ω → ℝ} (h : ∀ x, Integrable (fun z => f z x)) :
    Integrable fun z => r (f z) :=
  integrable_finsetSum _ fun x _ => (h x).const_mul _

lemma integral {f : ℝ → Ω → ℝ} (h : ∀ x, Integrable (fun z => f z x)) :
    (∫ z, r (f z)) = r (fun x => ∫ z, f z x) := by
  unfold run
  rw [integral_finsetSum _ (fun x _ => (h x).const_mul _)]
  simp_rw [integral_const_mul]

section
variable {ι : Type*} [Fintype ι] (F : ι → Read Ω) {w : ι → ℝ} (h : ∀ i, 0 ≤ w i)

def mixture : (∀ i, 0 ≤ w i) → Read Ω := fun p =>
  ⟨fun x => 𝔼 i, w i * (F i).weight x, fun x => avg_nn fun i => mul_nonneg (p i) ((F i).pos x)⟩

lemma mixture_run (f) : mixture F h f = 𝔼 i, w i * F i f := by
  simp only [run, mixture, Finset.mul_sum, Finset.expect_sum_comm, Finset.expect_mul, mul_assoc]

end

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {A : Type*} [MeasurableSpace A] (μ : Measure A)

def ofMap (f : A → Ω) : Read Ω :=
  ⟨fun x => (μ.map f).real {x}, fun _ => measureReal_nonneg⟩

lemma ofMap_run [IsFiniteMeasure μ] {f : A → Ω} (h : Measurable f) (g) :
    ofMap μ f g = ∫ x, g (f x) ∂μ := by
  rw [← integral_map h.aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  rfl

end Read
end OAI.NumberTheory.ShaFiniteness.Thermal
