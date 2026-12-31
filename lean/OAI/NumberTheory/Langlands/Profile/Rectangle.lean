module

public import OAI.NumberTheory.Langlands.Profile.Zoom

/-! Rectangles in profile interactions (Paper 1, `transfer:rectangles`). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable {f a b f' a' b' : Profile G}

/-- Rectangle `(a,b)` within relation `f`. -/
def Rect (f a b : Profile G) : Prop :=
  ∀ ⦃x y⦄, 0 < a x → 0 < b y →
    a x + b y / scale (x * y⁻¹) ≤ f (x * y⁻¹)

lemma Rect.mono (h : f.Rect a b) (hf : f ≤ f') (ha : a' ≤ a) (hb : b' ≤ b) :
    f'.Rect a' b' := by
  intro x y hx hy
  exact le_trans (add_le_add (ha x) (div_le_div_of_nonneg_right (hb y) (scale_pos _).le))
    ((h (hx.trans_le (ha x)) (hy.trans_le (hb y))).trans (hf _))

lemma rect_zero_left (f b : Profile G) : f.Rect 0 b :=
  fun _ _ hx => absurd hx (lt_irrefl _)

lemma rect_zero_right (f a : Profile G) : f.Rect a 0 :=
  fun _ _ _ hy => absurd hy (lt_irrefl _)

lemma rect_sup_left : f.Rect (a ⊔ a') b ↔ f.Rect a b ∧ f.Rect a' b := by
  constructor
  · exact fun h => ⟨h.mono le_rfl le_sup_left le_rfl, h.mono le_rfl le_sup_right le_rfl⟩
  · rintro ⟨h, h'⟩ x y
    rw [sup_apply]
    rcases max_choice (a x) (a' x) with e|e <;> rw [e]
    · exact @h x y
    · exact @h' x y

lemma rect_sup_right : f.Rect a (b ⊔ b') ↔ f.Rect a b ∧ f.Rect a b' := by
  constructor
  · exact fun h => ⟨h.mono le_rfl le_rfl le_sup_left, h.mono le_rfl le_rfl le_sup_right⟩
  · rintro ⟨h, h'⟩ x y
    rw [sup_apply]
    rcases max_choice (b y) (b' y) with e|e <;> rw [e]
    · exact @h x y
    · exact @h' x y

lemma rect_inf : (f ⊓ f').Rect a b ↔ f.Rect a b ∧ f'.Rect a b :=
  ⟨fun h => ⟨h.mono inf_le_left le_rfl le_rfl, h.mono inf_le_right le_rfl le_rfl⟩,
    fun h _ _ hx hy => le_min (h.1 hx hy) (h.2 hx hy)⟩

variable [IsTopologicalGroup G] [BorelSpace G]

lemma Rect.dual (h : f.Rect a b) : f.dual.Rect b a := by
  intro y x hy hx
  rw [show y * x⁻¹ = (x * y⁻¹)⁻¹ by rw [mul_inv_rev, inv_inv], dual_apply_inv,
    scale_inv, div_eq_mul_inv, inv_inv]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h hx hy) (scale_pos _).le)
  rw [mul_add, mul_div_cancel₀ _ (scale_pos _).ne', add_comm, mul_comm (a x)]

lemma rect_dual : f.dual.Rect a b ↔ f.Rect b a :=
  ⟨fun h => dual_dual f ▸ h.dual, .dual⟩

lemma Rect.right (h : f.Rect a b) (z : TimeGroup G) : f.Rect (a.right z) (b.right z) := by
  intro x y
  rw [right_apply, right_apply]
  simpa [mul_assoc] using @h (x * z⁻¹) (y * z⁻¹)

end OAI.NumberTheory.Langlands.Profile
