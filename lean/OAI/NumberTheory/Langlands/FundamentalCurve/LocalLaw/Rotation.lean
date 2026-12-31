module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Fusing

/-!
# Rotation lemmas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {Y : Type} [TopologicalSpace Y] {A : Arrays ℝ Y}
variable {R : Rotations D Y} {I J : Type}

namespace Rotations
variable (R)

lemma cancel (a b : D) (y : Y) : R.rot a⁻¹ b⁻¹ (R.rot a b y) = y := by
  rw [R.comp, mul_inv_cancel, mul_inv_cancel, R.one]

lemma injective (a b : D) : Function.Injective (R.rot a b) :=
  Function.LeftInverse.injective (R.cancel a b)

lemma commute (a b : D) (y) :
    R.rot a 1 (R.rot 1 b y) = R.rot 1 b (R.rot a 1 y) := by
  rw [R.comp, R.comp, mul_one, one_mul, mul_one, one_mul]

lemma tendsto {ι : Type*} {f : Filter ι}
    {a b : ι → kerTime D} {y : ι → Y} {a₀ b₀ : kerTime D} {y₀ : Y}
    (ha : Tendsto a f (𝓝 a₀)) (hb : Tendsto b f (𝓝 b₀)) (hy : Tendsto y f (𝓝 y₀)) :
    Tendsto (fun i => R.rot (a i) (b i) (y i)) f (𝓝 (R.rot a₀ b₀ y₀)) :=
  R.continuous.continuousAt.tendsto.comp ((ha.prodMk_nhds hb).prodMk_nhds hy)

end Rotations

/-- For fixed phases, all possible arrays are in a single orbit. -/
lemma Arrays.Fusion.orbit [Finite I] (h : A.Fusion R) {s : I → ℝ} {e v}
    (he : A.possible s e) (hv : A.possible s v) :
    ∃ l : I → kerTime D, ∀ i j, i ≠ j → v i j = R.rot (l i) (l j) (e i j) := by
  obtain ⟨w,hw,h₁,h₂⟩ := h.good.glue he hv (.inl) (.inr)
    (by rintro _ ⟨⟨i,rfl⟩,⟨j,h⟩⟩; cases h)
    (Sum.elim s s) (fun _ => rfl) (fun _ => rfl)
  choose l hl using fun i => h.fuse hw (.inl i) (.inr i) (by simp) rfl
  refine ⟨l, fun i j hij => ?_⟩
  have hi := (hl i (.inr j) (by simp) (fun h => hij (Sum.inr.inj h).symm)).1
  have hj := (hl j (.inl i) (fun h => hij (Sum.inl.inj h)) (by simp)).2
  rw [← h₂ i j hij, ← h₁ i j hij]
  exact hi.trans (by rw [hj, R.comp, mul_one, one_mul]; rfl)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
