module

public import OAI.NumberTheory.Langlands.RankPP.Ranked

/-!
# Predicate embeddings into initial intervals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankPP


variable {C : Ac}

/-- Rank-scaling (positive factor) embedding into an initial interval.
Used when changing object by a monomorphism. -/
structure Edge (S T : RankPP C) where
  app : ∀ {X}, S.pred X → T.pred X
  factor : ℝ
  pos : 0 < factor
  app_bot {X} : app (⊥ : S.pred X) = ⊥
  app_sup {X} (x y : S.pred X) : app (x ⊔ y) = app x ⊔ app y
  app_inf {X} (x y : S.pred X) : app (x ⊓ y) = app x ⊓ app y
  app_map {X Y} (f : Mor X Y) (x) : app (S.map f x) = T.map f (app x)
  app_pre {X Y} (f : Mor X Y) (y) : app (S.pre f y) = T.pre f (app y) ⊓ app ⊤
  rk_app {X} (x : S.pred X) : rk (app x) = factor * rk x

namespace Edge

variable {S T : RankPP C}

instance : CoeFun (S.Edge T) (fun _ => {X : C} → S.pred X → T.pred X) :=
  ⟨fun e => @e.app⟩

attribute [simp] app_bot app_sup app_inf app_map rk_app

/-- Fills its interval. -/
def Full (e : S.Edge T) : Prop :=
  ∀ ⦃X⦄ (x : T.pred X), x ≤ e ⊤ → ∃ y, e y = x

variable (e : S.Edge T) {X : C} {x y : S.pred X}

@[simp] theorem gap_app (x y : S.pred X) :
    gap (e x) (e y) = e.factor * gap x y := by
  rw [gap, gap, ← app_inf, rk_app, rk_app, mul_sub]

@[simp] theorem rdist_app (x y : S.pred X) :
    rdist (e x) (e y) = e.factor * rdist x y := by
  rw [rdist, rdist, gap_app, gap_app, mul_add]

@[simp] theorem dist_app (x y : S.pred X) :
    dist (e x) (e y) = e.factor * dist x y := e.rdist_app x y

@[simp] theorem app_le_app : e x ≤ e y ↔ x ≤ y := by
  rw [← gap_eq_zero, gap_app, mul_eq_zero, or_iff_right e.pos.ne', gap_eq_zero]

@[simp] theorem app_eq_app : e x = e y ↔ x = y := by
  simp only [le_antisymm_iff, app_le_app]

theorem mono : Monotone (e.app (X := X)) := fun _ _ => e.app_le_app.mpr

theorem le_top (x : S.pred X) : e x ≤ e ⊤ := e.mono _root_.le_top

theorem injective : Function.Injective (e.app (X := X)) :=
  fun _ _ => e.app_eq_app.mp

open scoped Classical in
/-- Restrict to the top of the interval, then pull back.
Returns bottom if the cut is not hit. -/
def down (z : T.pred X) : S.pred X :=
  if h : ∃ x, e x = z ⊓ e ⊤ then h.choose else ⊥

@[simp] theorem down_app (x : S.pred X) : e.down (e x) = x := by
  have hz := inf_eq_left.mpr (e.le_top x)
  have h : ∃ y, e y = e x ⊓ e ⊤ := ⟨x, hz.symm⟩
  rw [down, dite_eq_left h]
  exact e.injective (h.choose_spec.trans hz)

namespace Full

variable {e} (h : e.Full)

theorem app_down (h : e.Full) (z : T.pred X) : e (e.down z) = z ⊓ e ⊤ := by
  rw [down, dite_eq_left (h _ inf_le_right)]
  exact (h (z ⊓ e ⊤) inf_le_right).choose_spec

include h

theorem app_down_of_le {z : T.pred X} (hz : z ≤ e ⊤) : e (e.down z) = z := by
  rw [h.app_down, inf_eq_left.mpr hz]

theorem le_down_iff {z : T.pred X} : x ≤ e.down z ↔ e x ≤ z := by
  rw [← e.app_le_app, h.app_down, le_inf_iff, and_iff_left (e.le_top x)]

theorem down_mono : Monotone (e.down (X := X)) := fun _ _ hxy => by
  rw [← e.app_le_app, h.app_down, h.app_down]
  exact inf_le_inf hxy le_rfl

theorem down_top : e.down (⊤ : T.pred X) = ⊤ := by
  rw [← e.app_eq_app, h.app_down, top_inf_eq]

theorem down_inf (z w : T.pred X) : e.down (z ⊓ w) = e.down z ⊓ e.down w := by
  rw [← e.app_eq_app, e.app_inf, h.app_down, h.app_down, h.app_down]
  rw [inf_inf_inf_comm z, inf_idem]

end Full
end Edge

end OAI.NumberTheory.Langlands.RankPP
