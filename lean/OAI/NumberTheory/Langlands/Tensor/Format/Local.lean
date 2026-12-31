module

public import OAI.NumberTheory.Langlands.Tensor.Format
public import Mathlib.Basic.Real.Basic

/-!
# Locality of scores and separability of coefficient tensors

See Paper I “Scores on basis vectors”. In a full array
format, assigning scores to local letters induces a total score for each
entry by summing. In a sparse format we express the same additivity
by the predicate `Format.LocalSum`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Format

variable {X Y α β : Type}

/-- A total score per entry is a finite sum of scores for letters at
individual sites, plus a constant. -/
inductive LocalSum (A : Format X α) : (α → ℝ) → Prop
  | const (c : ℝ) : LocalSum A (fun _ => c)
  | site {σ} (x : X) (h : ∀ i j, A.eqAt x i j → σ i = σ j) : LocalSum A σ
  | add {σ τ} (hσ : LocalSum A σ) (hτ : LocalSum A τ) : LocalSum A (fun i => σ i + τ i)

/-- Take site `x` from index `i`, all others from `j`. -/
def Mix (A : Format X α) (x : X) (i j i' : α) : Prop :=
  A.eqAt x i' i ∧ ∀ y, y ≠ x → A.eqAt y i' j

/-- Factor condition on entries. In a full format over a field, says
the array is a pure tensor (possibly zero). -/
def Sep {K : Type*} [Mul K] (A : Format X α) (m : α → K) : Prop :=
  ∀ x i j i' j', A.Mix x i j i' → A.Mix x j i j' → m i * m j = m i' * m j'

namespace LocalSum

variable {A : Format X α} {σ : α → ℝ}

theorem congr (h : A.LocalSum σ) {τ : α → ℝ} (e : ∀ i, σ i = τ i) : A.LocalSum τ :=
  (funext e : σ = τ) ▸ h

theorem mul (h : A.LocalSum σ) (c : ℝ) : A.LocalSum (fun i => c * σ i) := by
  induction h with
  | const a => exact .const _
  | site x h => exact .site x (fun i j hij => congrArg (c * ·) (h i j hij))
  | add _ _ h₁ h₂ =>
    exact (h₁.add h₂).congr fun _ => (mul_add ..).symm

theorem neg (h : A.LocalSum σ) : A.LocalSum (fun i => -σ i) :=
  (h.mul (-1)).congr fun _ => neg_one_mul _

/-- Retain validity whenever every site remains readable at one site. -/
theorem comp (h : A.LocalSum σ) (f : β → α) {B : Format Y β}
    (hf : ∀ x, ∃ y, ∀ i j, B.eqAt y i j → A.eqAt x (f i) (f j)) :
    B.LocalSum (fun i => σ (f i)) := by
  induction h with
  | const c => exact .const _
  | site x h =>
    obtain ⟨y, hy⟩ := hf x
    exact .site y fun i j hij => h _ _ (hy i j hij)
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem map (h : A.LocalSum σ) (φ : X → Y) : (A.map φ).LocalSum σ :=
  h.comp id fun x => ⟨φ x, fun _ _ hij => hij x rfl⟩

theorem pull (h : A.LocalSum σ) (f : β ↪ α) :
    (A.pull f).LocalSum (fun i => σ (f i)) :=
  h.comp f fun x => ⟨x, fun _ _ hij => hij⟩

theorem prod (h : A.LocalSum σ) {B : Format X β} {τ}
    (k : B.LocalSum τ) : (A.prod B).LocalSum (fun i => σ i.1 + τ i.2) :=
  .add (h.comp Prod.fst fun x => ⟨x, fun _ _ hij => hij.1⟩)
    (k.comp Prod.snd fun x => ⟨x, fun _ _ hij => hij.2⟩)

theorem diag (s : Finset X) (hs : s.Nonempty) (σ : α → ℝ) :
    (Format.diag s hs).LocalSum σ := by
  obtain ⟨x, hx⟩ := hs
  exact .site x fun _ _ hij => congrArg σ (hij hx)

theorem single (x : X) (σ : α → ℝ) : (Format.single x).LocalSum σ :=
  .diag _ _ _

end LocalSum

end OAI.NumberTheory.Langlands.Tensor.Format
