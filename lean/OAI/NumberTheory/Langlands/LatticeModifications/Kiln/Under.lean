module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Oracle
import Mathlib.Tactic.Linarith

/-!
# Upper approximation
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Filter Topology Supply.Vacuum

variable {I : Type} {U : UFrame I}

def Under (U : UFrame I) (e a b : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, a i ≤ b i + e i + ε

def Close (U : UFrame I) (e a b : I → ℝ) : Prop :=
  Under U e a b ∧ Under U e b a

variable {e d a b x y : I → ℝ}

namespace Under

lemma via (h : Under U e a b)
    (k : ∀ᶠ i in U.f, x i - y i - d i ≤ a i - b i - e i) : Under U d x y := by
  intro ε hε
  filter_upwards [k,h ε hε] with i h₁ h₂
  linarith

lemma add (h : Under U e a b) (k : Under U d x y) :
    Under U (fun i => e i + d i) (fun i => a i + x i) (fun i => b i + y i) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with i h₁ h₂
  linarith

lemma neg (h : Under U e a b) : Under U e (fun i => -b i) (fun i => -a i) :=
  h.via (.of_forall fun i => by linarith)

lemma sub (h : Under U e a b) (k : Under U d y x) :
    Under U (fun i => e i + d i) (fun i => a i - x i) (fun i => b i - y i) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma of_eventually (h : ∀ᶠ i in U.f, a i ≤ b i + e i) : Under U e a b :=
  fun _ hε => h.mono fun _ hi => hi.trans (le_add_of_nonneg_right hε.le)

lemma of_limit {r s : ℝ} (h : Tendsto a U.f (𝓝 r)) (k : r ≤ s) :
    Under U (fun _ => 0) a (fun _ => s) :=
  fun _ hε => h.eventually (ge_mem_nhds (by linarith))

lemma of_limit_ge {r s : ℝ} (h : Tendsto b U.f (𝓝 r)) (k : s ≤ r) :
    Under U (fun _ => 0) (fun _ => s) b := by
  intro ε hε
  filter_upwards [h.eventually (le_mem_nhds (show s - ε < r by linarith))] with i hi
  change s - ε ≤ b i at hi
  linarith

end Under

namespace Close

lemma of_limit {r} (h : Tendsto a U.f (𝓝 r)) :
    Close U (fun _ => 0) a (fun _ => r) :=
  ⟨.of_limit h le_rfl, .of_limit_ge h le_rfl⟩

lemma via (h : Close U e a b)
    (k : ∀ᶠ i in U.f, |(x i - y i) - (a i - b i)| ≤ d i - e i) : Close U d x y :=
  ⟨h.1.via (k.mono fun _ hi => by linarith [(abs_le.mp hi).2]),
    h.2.via (k.mono fun _ hi => by linarith [(abs_le.mp hi).1])⟩

end Close

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
