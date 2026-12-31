module

public import OAI.NumberTheory.Langlands.TriCat.AddOn
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Gluing additive functions

Gluing principle used (cf. P5, cap:glue).

We give a direct proof: say an object has color 1 or 2 according as it comes from the
first or second subcategory. To assign cost to an arbitrary object, express it as a
two-step extension (first subobject color 1, quotient color 2) and add. To see this
works, consider the *relation* of being expressible this way with given cost. This
relation is closed under extensions with addition of costs: indeed any adjacent pieces
ordered 2 then 1 can be run the other way round, with the overall cost preserved. This is
where we use cross factorization: take cones on the two factors of the connecting map.
The closure implies every object can receive a cost. Since the cost of zero is forced,
by applying closure with a suspension the cost of every object is unique.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TriCat

open CategoryTheory Limits
open scoped ZeroObject

variable {C : TriCat} {G : Type*} [AddCommGroup G]
variable {S S₁ S₂ : C → Prop} {Q R : C → G}

lemma AddOn.zero (h : C.AddOn S Q) (hz : S 0) : Q 0 = 0 :=
  add_left_cancel (a := Q 0) ((h hz hz hz (C.id₁ _).ext).symm.trans (add_zero _).symm)

lemma AddOn.iso (h : C.AddOn S Q) (hz : S 0) {X Y : C} (hx : S X) (hy : S Y) (e : X ≅ Y) :
    Q X = Q Y := by
  rw [h hx hy hz ((C.id₁ X).ext.of_iso (.refl _) e (.refl _)), h.zero hz, add_zero]

/-- Existence of an extension. (For uniqueness see `Glue.unique`.) -/
theorem Glue.extend (h : C.Glue S S₁ S₂)
    (hq : C.AddOn S₁ Q) (hr : C.AddOn S₂ R) (hqr : ∀ X, S₁ X → S₂ X → Q X = R X) :
    ∃ F, C.AddOn S F ∧ (∀ X, S₁ X → F X = Q X) ∧ (∀ X, S₂ X → F X = R X) := by
  classical
  have h₁ := h.stable₁
  have h₂ := h.stable₂
  let Has (X : C) (a : G) := ∃ A B, S₁ A ∧ S₂ B ∧ C.ext A X B ∧ Q A + R B = a
  have left (A) (ha : S₁ A) : Has A (Q A) :=
    ⟨A, 0, ha, h₂.zero, (C.id₁ A).ext, by rw [hr.zero h₂.zero, add_zero]⟩
  have right (B) (hb : S₂ B) : Has B (R B) :=
    ⟨0, B, h₁.zero, hb, (C.id₂ B).ext, by rw [hq.zero h₁.zero, zero_add]⟩

  -- Interchange adjacent colors.
  have swap {A B X} (ha : S₁ A) (hb : S₂ B) (e : C.ext B X A) : Has X (R B + Q A) := by
    obtain ⟨D, s⟩ := C.exists_loop A
    have hd := (h₁.susp s).mp ha
    obtain ⟨f, _, t⟩ := e.rot' s
    obtain ⟨W, u, v, w₁, w₂, rfl⟩ := h.cross hd hb f
    obtain ⟨U, _, tu⟩ := C.cone u
    obtain ⟨V, _, tv⟩ := C.cone v
    have hu := h₁.right tu.ext hd w₁
    have hv := h₂.right tv.ext w₂ hb
    refine ⟨U, V, hu, hv, tu.oct_ext tv t, ?_⟩
    rw [hq w₁ hu ha (tu.ext.rot s), hqr W w₁ w₂, hr w₂ hb hv tv.ext, add_right_comm]

  -- Closure under extensions.
  have add {X Y Z a b} (e : C.ext X Y Z) (hx : Has X a) (hz : Has Z b) :
      Has Y (a + b) := by
    obtain ⟨X₁, X₂, x₁, x₂, ex, rfl⟩ := hx
    obtain ⟨Z₁, Z₂, z₁, z₂, ez, rfl⟩ := hz
    -- Reassociate as (X₁ (X₂ Z₁) Z₂).
    obtain ⟨W, e₁, ew⟩ := ex.assoc e
    obtain ⟨D, e₂, ed⟩ := ew.assoc' ez
    obtain ⟨A, B, ha, hb, eab, he⟩ := swap z₁ x₂ ed
    -- Reassociate X₁ ((A B) Z₂) as (X₁ A) (B Z₂).
    obtain ⟨V, e₃, ev⟩ := eab.assoc e₂
    obtain ⟨U, e₄, eu⟩ := e₁.assoc' e₃
    have hu := h₁.mid eu x₁ ha
    have hv := h₂.mid ev hb z₂
    refine ⟨U, V, hu, hv, e₄, ?_⟩
    rw [hq x₁ hu ha eu, hr hb hv z₂ ev, add_assoc, ← add_assoc (Q A), he,
      add_assoc (R X₂), add_assoc]

  have hex : S ≤ (fun X => ∃ a, Has X a) := by
    apply h.gen
    · rintro X Y Z ⟨a, hx⟩ ⟨b, hz⟩ e
      exact ⟨_, add e hx hz⟩
    · exact fun _ hx => ⟨_, left _ hx⟩
    · exact fun _ hx => ⟨_, right _ hx⟩
  choose! F hF using (show ∀ X, S X → ∃ a, Has X a from hex)

  -- Uniqueness of the cost, first at zero.
  have hzero {a} (h : Has 0 a) : a = 0 := by
    obtain ⟨A, B, ha, hb, e, rfl⟩ := h
    have hb' := h₁.right e ha h₁.zero
    rw [← hqr B hb' hb, ← hq ha h₁.zero hb' e, hq.zero h₁.zero]
  have uniq {X a} (hx : S X) (ha : Has X a) : F X = a := by
    obtain ⟨Y, s⟩ := C.exists_susp X
    have hb := hF Y ((h.stable.susp s).mpr hx)
    exact add_right_cancel
      ((hzero (add s.ext (hF X hx) hb)).trans (hzero (add s.ext ha hb)).symm)

  exact ⟨F,
    fun _ _ _ x y z e => uniq y (add e (hF _ x) (hF _ z)),
    fun X x => uniq (h.left X x) (left X x),
    fun X x => uniq (h.right X x) (right X x)⟩

end OAI.NumberTheory.Langlands.TriCat
