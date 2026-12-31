module

public import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Functorial families of predicates (marks)

Used as endpoints when taking a subquotient of a predicate system.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PP

variable {C : Ac}

/-- One predicate on every wire, stable under wire morphisms. -/
structure Mark (S : PP C) where
  val (X : C) : S.pred X
  stable {X Y : C} (f : Mor X Y) : S.map f (val X) ≤ val Y

namespace Mark

variable {S : PP C}

instance : CoeFun S.Mark (fun _ => (X : C) → S.pred X) := ⟨val⟩

theorem ext {a b : S.Mark} (h : ∀ X, a X = b X) : a = b := by
  cases a; cases b; congr; exact funext h

instance : Lattice S.Mark where
  le a b := ∀ X, a X ≤ b X
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k X := (h X).trans (k X)
  le_antisymm _ _ h k := ext fun X => (h X).antisymm (k X)
  inf a b := ⟨fun X => a X ⊓ b X, fun f => le_inf
    ((S.map_mono f inf_le_left).trans (a.stable f))
    ((S.map_mono f inf_le_right).trans (b.stable f))⟩
  sup a b := ⟨fun X => a X ⊔ b X, fun f => (S.map_sup ..).trans_le <|
    sup_le_sup (a.stable f) (b.stable f)⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k X := le_inf (h X) (k X)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h k X := sup_le (h X) (k X)

instance : BoundedOrder S.Mark where
  bot := ⟨fun _ => ⊥, fun f => (S.map_bot f).le⟩
  bot_le _ _ := bot_le
  top := ⟨fun _ => ⊤, fun _ => le_top⟩
  le_top _ _ := le_top

@[simp] theorem bot_apply (X : C) : (⊥ : S.Mark) X = ⊥ := rfl

@[simp] theorem top_apply (X : C) : (⊤ : S.Mark) X = ⊤ := rfl

@[simp] theorem sup_apply (a b : S.Mark) (X) : (a ⊔ b) X = a X ⊔ b X := rfl

@[simp] theorem inf_apply (a b : S.Mark) (X) : (a ⊓ b) X = a X ⊓ b X := rfl

end Mark

/-- Endpoints for taking a subquotient of a predicate system. -/
structure Track (S : PP C) where
  lo : S.Mark
  hi : S.Mark
  le : lo ≤ hi

end OAI.NumberTheory.Langlands.PP
