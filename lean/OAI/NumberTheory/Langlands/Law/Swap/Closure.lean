module

public import OAI.NumberTheory.Langlands.Law.Swap.API
public import OAI.CategoryTheory.Langlands.SeedOrigin
import OAI.NumberTheory.Langlands.Law.Swap.Light
import OAI.NumberTheory.Langlands.Law.Swap.Mill
import OAI.NumberTheory.Langlands.NeutralSeed.NeutralSeedBound

/-! P4 exchange of tensor positions. -/

public section
namespace OAI.NumberTheory.Langlands.Law.Swap

open CategoryTheory.Langlands

instance api : API := by
  constructor
  intro A _ _ _ _ _ B mark seed ι _ H hp op ha ε he
  have pos : 0 < ε/12 := div_pos he (by norm_num)
  obtain ⟨K,h,p⟩ := light op hp ha seed (show 0 < ε/12/8 by positivity)
  exact ⟨K,h,K.exchange he (K.complete pos p)⟩

/-- P4 `neutral:swap`. -/
theorem tensor_exchange {A : Ac.{0}} [Abel A] [Measured A] [Tensor A]
    [TensorMeasured A] [QLinear A] {c : ℝ} (hc : 0 < c) {d₀} (seed : NeutralSeed A c d₀)
    {ι : Type} [Fintype ι] {H : A} (hp : 0 < len A H)
    (op : ι → Mor H H) (ε : ℝ) (he : 0 < ε) :
    ∃ K : Kit (H := fun _ => H) (fun _ => op),
      Origin A c d₀ K.flag ∧ K.Exchange ε := by
  obtain ⟨B,s⟩ := NeutralSeed.toSeedOrigin.{0} c hc
  exact API.heterogeneous (s _ _ seed) (fun _ => hp) (fun _ => op)
    (fun _ _ _ _ _ _ _ _ => rfl) ε he

end OAI.NumberTheory.Langlands.Law.Swap
