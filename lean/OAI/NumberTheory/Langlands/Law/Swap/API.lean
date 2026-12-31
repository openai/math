module

public import OAI.NumberTheory.Langlands.Law.Swap.Defs
public import OAI.NumberTheory.Langlands.Law.Swap.Aligned
public import OAI.NumberTheory.Langlands.SeedMarked

/-!
# Exchange of tensor positions

Generalizes to two operator tuples (heterogeneous exchange)
when their one-copy linear ranks with arbitrary coefficients
are the same.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Law.Swap

class API : Prop where
  heterogeneous {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
    [QLinear A] {B} {mark : FlagMark A} (seed : SeedMarked B mark)
    {ι : Type} [Fintype ι] {H : Bool → A} (hp : ∀ s, 0 < len A (H s))
    (op : ∀ s, ι → Mor (H s) (H s)) (ha : Aligned (point op))
    (ε : ℝ) (he : 0 < ε) :
    ∃ K : Kit op, mark K.flag ∧ K.Exchange ε

variable [API] {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
  [QLinear A] {B : ℕ} {ι : Type} [Fintype ι]

theorem heterogeneous (seed : SeedAt A B)
    {H : Bool → A} (hp : ∀ s, 0 < len A (H s))
    (op : ∀ s, ι → Mor (H s) (H s)) (ha : Aligned (point op))
    (ε : ℝ) (he : 0 < ε) :
    ∃ K : Kit op, K.Exchange ε := by
  obtain ⟨K,-,h⟩ := API.heterogeneous seed.seedEventually.marked hp op ha ε he
  exact ⟨K,h⟩

theorem homogeneous (seed : SeedAt A B)
    {H : A} (hp : 0 < len A H)
    (op : ι → Mor H H) (ε : ℝ) (he : 0 < ε) :
    ∃ K : Kit (H := fun _ => H) (fun _ => op), K.Exchange ε :=
  heterogeneous seed (fun _ => hp) (fun _ => op)
    (fun _ _ _ _ _ _ _ _ => rfl) ε he

end OAI.NumberTheory.Langlands.Law.Swap
