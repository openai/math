module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Edges

/-! Test labels (self and distinct edges) for P2 §20. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open MeasureTheory Set Topology

/-- An oriented edge label, avoiding the identity in the self case. -/
@[ext] structure Label (D : Type) [Group D] [TopologicalSpace D] (I : Type) where
  i : I
  j : I
  f : D → ℝ
  test : NTest {u | i = j → u ≠ 1} f

namespace Label

variable {D : Type} [Group D] [TopologicalSpace D] {I J : Type}

/-- Label on distinct vertices. -/
@[simps] def edge (i j : I) (h : i ≠ j) (f : D → ℝ) (hf : NTest univ f) : Label D I :=
  ⟨i,j,f, by simpa [h]⟩

/-- Label on self edge. -/
@[simps] def self (i : I) (f : D → ℝ) (hf : NTest {1}ᶜ f) : Label D I :=
  ⟨i,i,f, by simpa [compl_singleton_eq]⟩

/-- Reindex. -/
@[simps] def map (e : I ↪ J) (p : Label D I) : Label D J :=
  ⟨e p.i, e p.j, p.f, by simpa using p.test⟩

omit [Group D] in
theorem mul_transport (e : D ≃ₜ D) {g : D → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    {s t : Set D} {f : D → ℝ} (hf : NTest s f) (he : e ⁻¹' s ⊆ t) :
    NTest t (fun x => g x * f (e x)) where
  continuous := hg.mul (hf.continuous.comp e.continuous)
  hasCompactSupport := (hf.hasCompactSupport.comp_homeomorph e).mul_left
  support := tsupport_mul_subset_right.trans ((tsupport_comp_subset_preimage f
    e.continuous).trans ((preimage_mono hf.support).trans he))
  nonneg x := mul_nonneg (hg0 x) (hf.nonneg _)

variable [MeasurableSpace D] [Setup D]

/-- Reverse orientation. -/
@[simps] def rev (p : Label D I) : Label D I :=
  ⟨p.j,p.i, checkTest p.f,
    mul_transport (Homeomorph.inv D) (continuous_scale.comp continuous_inv)
      (fun _ => (scale_pos _).le) p.test (by
        rintro x hx h rfl
        exact hx h.symm (inv_one))⟩

/-- Change lifts. -/
@[simps] def lift (a : I → D) (p : Label D I) : Label D I :=
  ⟨p.i,p.j, liftTest (a p.i) (a p.j) p.f,
    mul_transport ((Homeomorph.mulLeft (a p.i)).trans
      (Homeomorph.mulRight (a p.j)⁻¹)) continuous_const
      (fun _ => (scale_pos _).le) p.test (by
        rintro x hx h rfl
        exact hx h (by change _ * 1 * (a p.j)⁻¹ = 1; simp [h]))⟩

end Label
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
