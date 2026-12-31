module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Rect
public import OAI.NumberTheory.Langlands.Profile.ShadowBasic
public import OAI.NumberTheory.Langlands.Profile.Mass

/-! Geometric formulation of jet rectangles using subgraphs. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Profile TimeGroup Set Function

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [IsTopologicalGroup G] [BorelSpace G]

lemma FirstRect.of_cover {X P E : Profile G}
    (h : P.Covers (grow E.shadow X.adjoint.shadow)) :
    FirstRect X P E := by
  intro u x hx hu
  rw [covers_grow, shadow_adjoint] at h
  have k := h _ (shadow_mem hu) _ (mem_image_of_mem _ (shadow_mem hx))
  dsimp only [reflect] at k
  rw [mul_inv_cancel_right, scale_mul] at k
  exact le_of_lt (by
    rwa [mul_comm (scale x) _, mul_div_mul_right _ _ (scale_pos _).ne'] at k)

omit [IsTopologicalGroup G] [BorelSpace G] in
lemma SecondRect.of_cover {X P E : Profile G}
    (h : E.Covers (grow P.shadow X.shadow)) :
    SecondRect X P E :=
  fun _ _ hx hu => le_of_lt ((covers_grow _ _ _).mp h _ (shadow_mem hu) _ (shadow_mem hx))
lemma FirstRect.grow_subset {X P E : Profile G} (h : FirstRect X P E)
    (hc : IsClosed X.subgraph) (he : IsClosed E.subgraph) :
    grow E.shadow X.adjoint.shadow ⊆ P.subgraph := by
  rw [shadow_adjoint, shadow, shadow, hc.closure_eq, he.closure_eq]
  rintro _ ⟨⟨a,v⟩, ⟨ae, vp, ve⟩, _, ⟨⟨x,w⟩, ⟨xp, wp, wx⟩, rfl⟩, rfl⟩
  change 0 < E a at ae
  change 0 < X x at xp
  have k : E a + scale x * X x / scale a ≤ P (a * x⁻¹) := by
    have g := h (a * x⁻¹) x xp
    rw [inv_mul_cancel_right, scale_mul, scale_inv, ← div_eq_mul_inv,
      div_div_eq_mul_div, mul_comm (X x)] at g
    exact g ae
  have sa := scale_pos a
  have sx := scale_pos x
  change 0 < P (a * x⁻¹) ∧ 0 ≤ v + scale x * w / scale a ∧
    v + scale x * w / scale a ≤ P (a * x⁻¹)
  exact ⟨lt_of_lt_of_le (by positivity) k,
    add_nonneg vp (div_nonneg (mul_nonneg sx.le wp) sa.le),
    (add_le_add ve (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left wx sx.le) sa.le)).trans k⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
