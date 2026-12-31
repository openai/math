module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Price

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Price

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

instance : Zero (Price k R) := ⟨⟨0, fun _ => le_rfl, fun _ => rfl⟩⟩

instance : Add (Price k R) := ⟨fun a b => {
  toLinearMap := a.toLinearMap + b.toLinearMap
  nonneg' h := add_nonneg (a.nonneg h) (b.nonneg h)
  prin_eq' u := by simp
}⟩

@[simp] lemma zero_apply (D) : (0 : Price k R) D = 0 := rfl
@[simp] lemma add_apply (a b : Price k R) (D) : (a+b) D = a D + b D := rfl

instance : AddCommMonoid (Price k R) where
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  add_comm _ _ := ext fun _ => add_comm _ _
  add_zero _ := ext fun _ => add_zero _
  zero_add _ := ext fun _ => zero_add _
  nsmul := nsmulRec

lemma sum_apply {ι : Type*} (s : Finset ι) (a : ι → Price k R) (D) :
    (∑ i ∈ s, a i) D = ∑ i ∈ s, a i D :=
  map_sum (⟨⟨fun a => a D, rfl⟩, fun _ _ => rfl⟩ : Price k R →+ ℝ) _ _

def scale (a : Price k R) {c : ℝ} (hc : 0 ≤ c) : Price k R where
  toLinearMap := c • a.toLinearMap
  nonneg' h := mul_nonneg hc (a.nonneg h)
  prin_eq' u := by simp

@[simp] lemma scale_apply (a : Price k R) {c : ℝ} (hc : 0 ≤ c) (D) :
    a.scale hc D = c * a D := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Price
