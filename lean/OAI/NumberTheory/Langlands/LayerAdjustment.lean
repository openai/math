module

public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
public import OAI.NumberTheory.Langlands.ERealIntegral
import OAI.NumberTheory.Langlands.Lovasz

/-!
# Layer adjustments

For two degrees differing by a real layer-integrable term, the Lovasz
extensions differ by that layer integral. Works even with both tails divergent
in the convention of `eIntegral`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Langlands
open _root_.MeasureTheory

section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → EReal}

private theorem bot_of_not_lower (hf : AEMeasurable f μ) (h : ¬LowerIntegrable f μ) :
    eIntegral μ f = ⊥ := by
  have eq : (∫⁻ x, (-f x).toENNReal ∂μ) = ⊤ :=
    (not_lt_top_iff.mp fun k => h ⟨hf,k⟩)
  simp [eIntegral,eq]

theorem eIntegral_adjust {d : α → ℝ} (hd : Integrable d μ)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h : ∀ x, g x = f x + ↑(d x)) :
    eIntegral μ g = eIntegral μ f + ↑(∫ x, d x ∂μ) := by
  by_cases k : LowerIntegrable f μ
  · rw [funext h, eIntegral_add_lower k hd.lowerIntegrable, eIntegral_coe hd]
  case neg =>
    have h' : f = fun x => g x + ↑(-d x) := by
      ext x
      rw [h, add_assoc, ← EReal.coe_add]; simp
    have n : ¬LowerIntegrable g μ := fun i =>
      k (by rw [h']; exact i.add hd.neg.lowerIntegrable)
    rw [bot_of_not_lower hg n, bot_of_not_lower hf k, EReal.bot_add]

end


namespace Score

variable {L : Type*} [CompleteLattice L]

/-- Integration over cuts, with centered correction. -/
def ByLayer (F : Score L) (g : L → ℝ) (x : ℝ) : Prop :=
  let f t := g (F.ge t) - if t ≤ 0 then g ⊤ else 0
  Integrable f ∧ x = ∫ t, f t

namespace ByLayer

variable {F : Score L} {g j : L → ℝ} {x y : ℝ}

theorem zero (F : Score L) : F.ByLayer (fun _ => 0) 0 := by simp [ByLayer]

theorem mul (h : F.ByLayer g x) (c : ℝ) :
    F.ByLayer (fun u => c * g u) (c * x) := by
  simp only [ByLayer, ← mul_ite_zero, ← mul_sub, integral_const_mul]
  exact ⟨h.1.const_mul c, congrArg _ h.2⟩

theorem add (h : F.ByLayer g x) (k : F.ByLayer j y) :
    F.ByLayer (fun u => g u + j u) (x+y) := by
  have e (t : ℝ) (a b : ℝ) :
      (if t ≤ 0 then a+b else 0) =
        (if t ≤ 0 then a else 0) + (if t ≤ 0 then b else 0) := by split <;> simp
  simp only [ByLayer,e,add_sub_add_comm]
  refine ⟨h.1.add k.1, ?_⟩
  rw [h.2,k.2,integral_add h.1 k.1]

theorem sum {ι : Type*} {g : ι → L → ℝ} {x : ι → ℝ} {S : Finset ι}
    (h : ∀ i ∈ S, F.ByLayer (g i) (x i)) :
    F.ByLayer (fun u => ∑ i ∈ S, g i u) (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero F
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem lovasz [Ranked L] {D E : Degree L} (h : F.ByLayer g x)
    (k : ∀ u, E u = D u + ↑(g u)) :
    E.lovasz F = D.lovasz F + ↑x := by
  rw [h.2]
  refine eIntegral_adjust h.1 (D.measurable_layer F).aemeasurable
    (E.measurable_layer F).aemeasurable fun t => ?_
  unfold Degree.layer
  split
  · rw [k, k ⊤, EReal.coe_sub, sub_eq_add_neg, sub_eq_add_neg,
      EReal.neg_add, sub_eq_add_neg, sub_eq_add_neg, add_add_add_comm]
    all_goals simp
  · simp [k]

end OAI.NumberTheory.Langlands.Score.ByLayer
