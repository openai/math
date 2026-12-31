module

public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.NumberTheory.Langlands.PP.IsoMore
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! Basic cylinder and rectangle calculus. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TensorPP

open scoped Ac

variable {C : Ac} [Tensor C] {X X' Y Y' : C}

section Raw

variable {P Q : RawPP C} (T : TensorPP P)

theorem ext {T U : TensorPP P} (h : ∀ Y {X} (a : P.pred X), T.cyl Y a = U.cyl Y a) : T = U := by
  have : @T.cyl = @U.cyl := funext fun y => funext fun _ => funext (h y)
  cases T; cases U; cases this; rfl

theorem cyl_mono (Y : C) : Monotone (T.cyl Y (X := X)) :=
  fun _ _ h => inf_eq_left.mp (by rw [← cyl_inf, inf_eq_left.mpr h])

variable {T} {U : TensorPP Q} {h : P.Hom Q}

theorem Compat.lcyl (k : T.Compat U h) (X : C) (b : P.pred Y) :
    h (T.lcyl X b) = U.lcyl X (h b) := by
  unfold TensorPP.lcyl
  rw [h.app_map, k]

theorem Compat.rect (k : T.Compat U h) (a : P.pred X) (b : P.pred Y) :
    h (T.rect a b) = U.rect (h a) (h b) := by
  unfold TensorPP.rect
  rw [h.app_inf, k, k.lcyl]

end Raw

variable {P : PP C} (T : TensorPP P.toRawPP)

@[simp] theorem lcyl_top (X : C) : T.lcyl X (⊤ : P.pred Y) = ⊤ := by
  unfold lcyl; rw [cyl_top, P.map_hom_top]

@[simp] theorem lcyl_bot (X : C) : T.lcyl X (⊥ : P.pred Y) = ⊥ := by
  unfold lcyl; rw [cyl_bot, P.map_bot]

@[simp] theorem lcyl_sup (X : C) (a b : P.pred Y) :
    T.lcyl X (a ⊔ b) = T.lcyl X a ⊔ T.lcyl X b := by
  unfold lcyl; rw [cyl_sup, P.map_sup]

@[simp] theorem lcyl_inf (X : C) (a b : P.pred Y) :
    T.lcyl X (a ⊓ b) = T.lcyl X a ⊓ T.lcyl X b := by
  unfold lcyl; rw [cyl_inf, P.map_hom_inf]

theorem lcyl_mono (X : C) : Monotone (T.lcyl (Y := Y) X) :=
  fun _ _ h => P.map_mono _ (T.cyl_mono _ h)

theorem lcyl_map (X : C) (g : Mor Y Y') (b : P.pred Y) :
    T.lcyl X (P.map g b) = P.map (X ◁ₐ g) (T.lcyl X b) := by
  unfold lcyl; rw [cyl_map]
  exact P.map_hom_map _ _ (tBraid_nat g (aid X)) _

theorem lcyl_pre (X : C) (g : Mor Y Y') (b : P.pred Y') :
    T.lcyl X (P.pre g b) = P.pre (X ◁ₐ g) (T.lcyl X b) := by
  unfold lcyl; rw [cyl_pre]
  exact P.map_hom_pre _ _ (tBraid_nat g (aid X)) _

def lcylHom (X : C) : P.toRawPP.Hom (P.toRawPP.pull (tLeft X)) where
  app := T.lcyl X
  app_top := T.lcyl_top _
  app_bot := T.lcyl_bot _
  app_inf := T.lcyl_inf _
  app_sup := T.lcyl_sup _
  app_map := T.lcyl_map _
  app_pre := T.lcyl_pre _

theorem lcyl_nat (f : Mor X X') (b : P.pred Y) :
    P.map (f ▷ₐ Y) (T.lcyl X b) ≤ T.lcyl X' b := by
  unfold lcyl
  rw [← P.map_hom_map _ _ (tBraid_nat (aid Y) f)]
  exact P.map_mono _ (T.cyl_nat f b)

theorem braid_lcyl (X : C) (b : P.pred Y) :
    P.map (tBraid X Y).hom (T.lcyl X b) = T.cyl X b := by
  unfold lcyl
  rw [← P.map_seq, tSymmetry, P.map_aid]

theorem cyl_iso (g : IsoA Y Y') (a : P.pred X) :
    P.map (X ◁ₐ g.hom) (T.cyl Y a) = T.cyl Y' a := by
  apply le_antisymm (T.cyl_nat g.hom a)
  have h := P.map_mono (X ◁ₐ g.hom) (T.cyl_nat g.inv a)
  rw [← P.map_seq, ← wl_seq, g.inv_hom, tMap_aid, P.map_aid] at h
  exact h

theorem lcyl_iso (f : IsoA X X') (b : P.pred Y) :
    P.map (f.hom ▷ₐ Y) (T.lcyl X b) = T.lcyl X' b := by
  unfold lcyl; rw [← P.map_hom_map _ _ (tBraid_nat (aid Y) f.hom), T.cyl_iso]

theorem map_cyl_le (f : Mor X X') (g : Mor Y Y') (a : P.pred X) :
    P.map (f ⊗ₐ g) (T.cyl Y a) ≤ T.cyl Y' (P.map f a) := by
  rw [← wl_seq_wr, P.map_seq, T.cyl_map]
  exact P.map_mono _ (T.cyl_nat g a)

theorem map_lcyl_le (f : Mor X X') (g : Mor Y Y') (b : P.pred Y) :
    P.map (f ⊗ₐ g) (T.lcyl X b) ≤ T.lcyl X' (P.map g b) := by
  rw [← wr_seq_wl, P.map_seq, T.lcyl_map]
  exact P.map_mono _ (T.lcyl_nat f b)

theorem map_cyl (f : Mor X X') (g : IsoA Y Y') (a : P.pred X) :
    P.map (f ⊗ₐ g.hom) (T.cyl Y a) = T.cyl Y' (P.map f a) := by
  rw [← wl_seq_wr, P.map_seq, T.cyl_iso, T.cyl_map]

theorem map_lcyl (f : IsoA X X') (g : Mor Y Y') (b : P.pred Y) :
    P.map (f.hom ⊗ₐ g) (T.lcyl X b) = T.lcyl X' (P.map g b) := by
  rw [← wr_seq_wl, P.map_seq, T.lcyl_iso, T.lcyl_map]

section Rectangle

variable (a : P.pred X) (b : P.pred Y)

theorem rect_le_cyl : T.rect a b ≤ T.cyl Y a := inf_le_left

theorem rect_le_lcyl : T.rect a b ≤ T.lcyl X b := inf_le_right

@[simp] theorem rect_top : T.rect a (⊤ : P.pred Y) = T.cyl Y a := by
  unfold rect; rw [lcyl_top, inf_top_eq]

@[simp] theorem top_rect : T.rect (⊤ : P.pred X) b = T.lcyl X b := by
  unfold rect; rw [cyl_top, top_inf_eq]

@[simp] theorem rect_bot : T.rect a (⊥ : P.pred Y) = ⊥ := by
  unfold rect; rw [lcyl_bot, inf_bot_eq]

@[simp] theorem bot_rect : T.rect (⊥ : P.pred X) b = ⊥ := by
  unfold rect; rw [cyl_bot, bot_inf_eq]

theorem rect_mono {a a' : P.pred X} {b b' : P.pred Y} (ha : a ≤ a') (hb : b ≤ b') :
    T.rect a b ≤ T.rect a' b' :=
  inf_le_inf (T.cyl_mono _ ha) (T.lcyl_mono _ hb)

theorem braid_rect :
    P.map (tBraid X Y).hom (T.rect a b) = T.rect b a := by
  unfold rect; rw [P.map_hom_inf, T.braid_lcyl]
  exact inf_comm _ _

end Rectangle

theorem rect_inf_inf (a a' : P.pred X) (b b' : P.pred Y) :
    T.rect (a ⊓ a') (b ⊓ b') = T.rect a b ⊓ T.rect a' b' := by
  unfold rect; rw [cyl_inf, lcyl_inf, inf_inf_inf_comm]

theorem rect_inf (a : P.pred X) (b b' : P.pred Y) :
    T.rect a (b ⊓ b') = T.rect a b ⊓ T.rect a b' := by
  simpa only [inf_idem] using T.rect_inf_inf a a b b'

theorem inf_rect (a a' : P.pred X) (b : P.pred Y) :
    T.rect (a ⊓ a') b = T.rect a b ⊓ T.rect a' b := by
  simpa only [inf_idem] using T.rect_inf_inf a a' b b

theorem map_rect_le (f : Mor X X') (g : Mor Y Y') (a : P.pred X) (b : P.pred Y) :
    P.map (f ⊗ₐ g) (T.rect a b) ≤ T.rect (P.map f a) (P.map g b) :=
  le_inf ((P.map_mono _ (T.rect_le_cyl a b)).trans (T.map_cyl_le f g a))
    ((P.map_mono _ (T.rect_le_lcyl a b)).trans (T.map_lcyl_le f g b))

theorem map_wr_rect_le (f : Mor X X') (a : P.pred X) (b : P.pred Y) :
    P.map (f ▷ₐ Y) (T.rect a b) ≤ T.rect (P.map f a) b := by
  simpa only [P.map_aid] using T.map_rect_le f (aid Y) a b

theorem map_wl_rect_le (g : Mor Y Y') (a : P.pred X) (b : P.pred Y) :
    P.map (X ◁ₐ g) (T.rect a b) ≤ T.rect a (P.map g b) := by
  simpa only [P.map_aid] using T.map_rect_le (aid X) g a b

theorem iso_rect (f : IsoA X X') (g : IsoA Y Y') (a : P.pred X) (b : P.pred Y) :
    P.map (f.hom ⊗ₐ g.hom) (T.rect a b) = T.rect (P.map f.hom a) (P.map g.hom b) := by
  unfold rect
  rw [← IsoA.tensor_hom, P.map_hom_inf, IsoA.tensor_hom, T.map_cyl, T.map_lcyl]

/-- Inverse image in one variable, relativized to the other predicate.
No interchange hypothesis needed. -/
theorem rect_pre_left (f : Mor X X') (a : P.pred X') (b : P.pred Y) :
    T.rect (P.pre f a) b = P.pre (f ▷ₐ Y) (T.rect a b) ⊓ T.lcyl X b := by
  unfold rect
  rw [T.cyl_pre, P.pre_inf, inf_assoc, inf_eq_right.mpr (P.map_le_iff.mp (T.lcyl_nat f b))]

theorem rect_pre_right (g : Mor Y Y') (a : P.pred X) (b : P.pred Y') :
    T.rect a (P.pre g b) = T.cyl Y a ⊓ P.pre (X ◁ₐ g) (T.rect a b) := by
  unfold rect
  rw [T.lcyl_pre, P.pre_inf, ← inf_assoc, inf_eq_left.mpr (P.map_le_iff.mp (T.cyl_nat g a))]

namespace Interchange

variable {T}

theorem left (h : T.Interchange) (f : Mor X X') (a : P.pred X) (b : P.pred Y) :
    P.map (f ▷ₐ Y) (T.rect a b) = T.rect (P.map f a) b := h f a b

theorem right (h : T.Interchange) (g : Mor Y Y') (a : P.pred X) (b : P.pred Y) :
    P.map (X ◁ₐ g) (T.rect a b) = T.rect a (P.map g b) := by
  apply P.map_hom_injective (tBraid X Y')
  rw [P.map_hom_map _ _ (tBraid_nat (aid X) g), T.braid_rect, T.braid_rect, h.left]

theorem map_rect (h : T.Interchange) (f : Mor X X') (g : Mor Y Y') (a : P.pred X) (b : P.pred Y) :
    P.map (f ⊗ₐ g) (T.rect a b) = T.rect (P.map f a) (P.map g b) := by
  rw [← wr_seq_wl, P.map_seq, h.left, h.right]

end Interchange

end OAI.NumberTheory.Langlands.TensorPP
