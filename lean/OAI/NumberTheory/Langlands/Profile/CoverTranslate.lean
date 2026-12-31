module

public import OAI.NumberTheory.Langlands.Profile.ShadowBasic

/-! Right translate of a covered pair with central test. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open TimeGroup
open scoped NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {A B b : Profile G} (z : TimeGroup G)

/-- Zoom a test in time only. -/
@[expose] def amplify (b : Profile G) (z : TimeGroup G) : Profile G :=
  let r : ℝ≥0 := ⟨scale z,z.scale_pos.le⟩
  r • b

private theorem unr {x} (hx : x ∈ (A.right z).shadow) :
    (x.1 * z⁻¹, x.2) ∈ A.shadow := by
  have h : Set.MapsTo (fun x : TimeGroup G × ℝ => (x.1 * z⁻¹,x.2))
      (A.right z).subgraph A.subgraph := fun _ h => h
  exact h.closure (by fun_prop) hx

variable (hb : ∀ y, b (z * y * z⁻¹) = b y)
include hb

omit [BorelSpace G] in
private theorem unamp {x} (hx : x ∈ (b.amplify z).shadow) :
    (z * x.1 * z⁻¹,x.2 / scale z) ∈ b.shadow := by
  have h : Set.MapsTo (fun x : TimeGroup G × ℝ => (z*x.1*z⁻¹,x.2 / scale z))
      (b.amplify z).subgraph b.subgraph := by
    rintro x ⟨p,n,h⟩
    change 0 < scale z * b x.1 at p
    refine ⟨?_, div_nonneg n z.scale_pos.le, (div_le_iff₀' z.scale_pos).mpr ?_⟩
    · rw [hb]; exact pos_of_mul_pos_right p z.scale_pos.le
    · rw [hb]; exact h
  exact h.closure (by fun_prop) hx

theorem right_covers_grow (h : B.Covers (grow A.shadow b.shadow)) :
    (B.right z).Covers (grow (A.right z).shadow (b.amplify z).shadow) := by
  rw [covers_grow] at h ⊢
  intro x hx y hy
  rw [right_apply]
  have k := h _ (unr z hx) _ (unamp z hb hy)
  dsimp only at k
  rw [show x.1 * z⁻¹ * (z * y.1 * z⁻¹) = x.1 * y.1 * z⁻¹ by group,
    scale_mul, scale_inv, ← div_eq_mul_inv,
    div_div_div_cancel_right₀ (scale_pos z).ne'] at k
  exact k

theorem right_covers_upper (h : b.Covers (upper A B)) :
    (b.amplify z).Covers (upper (A.right z) (B.right z)) := by
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := (mem_upper ..).mp hp
  have k := h _ ((mem_upper ..).mpr ⟨_,unr z hx,_,unr z hy,rfl⟩)
  dsimp only at k
  rw [show (x.1 * z⁻¹)⁻¹ * (y.1 * z⁻¹) = z * (x.1⁻¹ * y.1) * z⁻¹ by group,
    hb, scale_mul, scale_inv, ← div_eq_mul_inv, div_mul_eq_mul_div] at k
  exact (div_lt_iff₀' z.scale_pos).mp k

end OAI.NumberTheory.Langlands.Profile
