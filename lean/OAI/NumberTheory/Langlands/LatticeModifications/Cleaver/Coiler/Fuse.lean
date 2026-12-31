module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Pad

/-! # Fusing a bifunctor from values on forward pairs

Packages the elementary descent of arrow assignments on representatives.
Representative arrows need only exist for pairs which support some
nonzero morphism. Chosen representatives needn't compose.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

open CategoryTheory Rees

variable {S X C : Type} [SmallCategory S] [SmallCategory X]
  [SmallCategory C] {d : S → X → Prop}

/-- Assignment on a Pad. -/
structure Coiler (d : S → X → Prop) (C : Type) [SmallCategory C] where
  obj : Pad d → C
  rel {a b : Pad d} : (a.s ⟶ b.s) → (a.x ⟶ b.x) → (obj a ⟶ obj b) → Prop

variable [Preadditive S] [Preadditive X] [Preadditive C]

namespace Coiler

structure Sound (u : Coiler d C) : Prop where
  exists_rel {a b : Pad d} (f : a.s ⟶ b.s) (h : f ≠ 0) (g) :
    ∃ y : u.obj a ⟶ u.obj b, u.rel f g y
  unique {a b f g} {y z : u.obj a ⟶ u.obj b} :
    u.rel f g y → u.rel f g z → y = z
  thin {a b g} {y : u.obj a ⟶ u.obj b} :
    u.rel 0 g y → y = 0
  id (a) : u.rel (𝟙 _) (𝟙 _) (𝟙 (u.obj a))
  seq {a b c f g f' g'} {y : u.obj a ⟶ u.obj b} {z : u.obj b ⟶ u.obj c} :
    u.rel f g y → u.rel f' g' z → u.rel (f ≫ f') (g ≫ g') (y ≫ z)
  addS {a b f f' g} {y z : u.obj a ⟶ u.obj b} :
    u.rel f g y → u.rel f' g z → u.rel (f + f') g (y + z)
  addX {a b f g} {y : u.obj a ⟶ u.obj b} :
    u.rel f g y → ∀ g', ∃ z, u.rel f g' z ∧ u.rel f (g + g') (y + z)

namespace Sound

variable {u : Coiler d C} (h : u.Sound) {a b : Pad d}

open Classical in
def arrow (f : a.s ⟶ b.s) (g : a.x ⟶ b.x) : u.obj a ⟶ u.obj b :=
  if e : f = 0 then 0 else
    (h.exists_rel (a := a) (b := b) f e g).choose

lemma arrow_zero (a b : Pad d) (g) : h.arrow (a := a) (b := b) 0 g = 0 :=
  dite_eq_left rfl

lemma arrow_rel {f g} {y : u.obj a ⟶ u.obj b} (r : u.rel f g y) :
    h.arrow f g = y := by
  unfold arrow
  split
  · subst f; exact (h.thin r).symm
  · rename_i e
    exact h.unique (h.exists_rel f e g).choose_spec r

lemma rel_arrow {f : a.s ⟶ b.s} (e : f ≠ 0) (g) :
    u.rel f g (h.arrow (a := a) (b := b) f g) := by
  rw [arrow, dite_eq_right e]
  exact (h.exists_rel f e g).choose_spec

lemma arrow_addS (a b : Pad d) (f f' g) :
    h.arrow (a := a) (b := b) (f + f') g = h.arrow f g + h.arrow f' g := by
  by_cases e : f = 0
  · simp [e, arrow_zero]
  by_cases e' : f' = 0
  · simp [e', arrow_zero]
  exact h.arrow_rel (h.addS (h.rel_arrow e _) (h.rel_arrow e' _))

lemma arrow_addX (a b : Pad d) (f g g') :
    h.arrow (a := a) (b := b) f (g + g') = h.arrow f g + h.arrow f g' := by
  by_cases e : f = 0
  · simp [e, arrow_zero]
  obtain ⟨z, rz, r⟩ := h.addX (h.rel_arrow (a := a) (b := b) e g) g'
  rw [h.arrow_rel rz]
  exact h.arrow_rel r

def functor : Pad d ⥤ C where
  obj := u.obj
  map f := h.arrow f.s f.x
  map_id _ := h.arrow_rel (h.id _)
  map_comp f g := by
    rw [Pad.comp_s, Pad.comp_x]
    by_cases e : f.s = 0
    · simp [e, arrow_zero]
    by_cases e' : g.s = 0
    · simp [e', arrow_zero]
    exact h.arrow_rel (h.seq (h.rel_arrow e _) (h.rel_arrow e' _))

end Sound
end Coiler
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
