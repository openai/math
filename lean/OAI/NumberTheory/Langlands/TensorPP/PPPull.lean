module

public import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-! Pulling back cylinders along a tensor functor. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TensorPP

open scoped Ac

universe u

variable {C D : Ac.{u}} [Tensor C] [Tensor D] {P : PP D} (T : TensorPP P.toRawPP)
  (F : TFun C D) {X X' Y Y' : C}

private theorem mul_wr (f : Mor X X') (Y : C) :
    F.map f ▷ₐ F Y ≫ₐ (F.mul _ _).hom = (F.mul _ _).hom ≫ₐ F.map (f ▷ₐ Y) := by
  simpa only [F.map_aid] using F.mul_nat f (aid Y)

private theorem mul_wl (X : C) (g : Mor Y Y') :
    F X ◁ₐ F.map g ≫ₐ (F.mul _ _).hom = (F.mul _ _).hom ≫ₐ F.map (X ◁ₐ g) := by
  simpa only [F.map_aid] using F.mul_nat (aid X) g

/-- Pullback along a tensor functor. -/
def pull : TensorPP (P.pull F.toAF).toRawPP where
  cyl Y {X} a := P.map (F.mul X Y).hom (T.cyl (F Y) a)
  cyl_top Y := by
    intro X
    change P.map _ (T.cyl _ (⊤ : P.pred (F X))) = _
    rewrite [T.cyl_top, P.map_hom_top]
    rfl
  cyl_bot Y := by
    intro X
    change P.map _ (T.cyl _ (⊥ : P.pred (F X))) = _
    rewrite [T.cyl_bot, P.map_bot]
    rfl
  cyl_sup Y X a b := by
    change P.pred (F X) at a b
    change P.map _ (T.cyl _ (a ⊔ b)) = _
    rewrite [T.cyl_sup, P.map_sup]
    rfl
  cyl_inf Y X a b := by
    change P.pred (F X) at a b
    change P.map _ (T.cyl _ (a ⊓ b)) = _
    rewrite [T.cyl_inf, P.map_hom_inf]
    rfl
  cyl_map Y X X' f a := by
    change P.map _ (T.cyl _ (P.map (F.map f) a)) = _
    rewrite [T.cyl_map, P.map_hom_map _ _ (mul_wr F f Y)]
    rfl
  cyl_pre Y X X' f a := by
    change P.map _ (T.cyl _ (P.pre (F.map f) a)) = _
    rewrite [T.cyl_pre, P.map_hom_pre _ _ (mul_wr F f Y)]
    rfl
  cyl_nat {X Y Y'} g a := by
    change P.map (F.map (X ◁ₐ g)) (P.map (F.mul X Y).hom (T.cyl _ a)) ≤
      P.map _ (T.cyl _ a)
    rw [← P.map_hom_map _ _ (mul_wl F X g)]
    exact P.map_mono _ (T.cyl_nat (F.map g) a)
  cyl_assoc {X} a Y Z := by
    change P.map (F.map (tAssoc X Y Z).hom)
      (P.map (F.mul _ _).hom (T.cyl _ (P.map (F.mul X Y).hom (T.cyl _ a)))) = _
    rw [T.cyl_map, ← P.map_seq, ← P.map_seq, F.assoc, P.map_seq, P.map_seq,
      T.cyl_assoc, T.cyl_iso]
  cyl_unit {X} a := by
    change P.map (F.map (tRUnit X).hom) (P.map (F.mul X (tUnit C)).hom (T.cyl _ a)) = _
    rw [← T.cyl_iso F.unit, ← P.map_seq, ← P.map_seq, F.runit, T.cyl_unit]

theorem pull_cyl (Y : C) (a : (P.pull F.toAF).pred X) :
    (T.pull F).cyl Y a = P.map (F.mul X Y).hom (T.cyl (F Y) a) := rfl

theorem pull_lcyl (X : C) (b : (P.pull F.toAF).pred Y) :
    (T.pull F).lcyl X b = P.map (F.mul X Y).hom (T.lcyl (F X) b) := by
  change P.map (F.map (tBraid Y X).hom) (P.map (F.mul Y X).hom (T.cyl _ b)) = _
  rewrite [← P.map_seq, F.braid, P.map_seq]
  rfl

theorem pull_rect (a : (P.pull F.toAF).pred X) (b : (P.pull F.toAF).pred Y) :
    (T.pull F).rect a b = P.map (F.mul X Y).hom (T.rect a b) := by
  unfold rect
  rewrite [pull_cyl, pull_lcyl, P.map_hom_inf]
  rfl

variable {T}

theorem Interchange.pull (h : T.Interchange) : (T.pull F).Interchange := by
  intro X X' Y f a b
  rw [pull_rect, pull_rect]
  change P.map (F.map (f ▷ₐ Y)) (P.map (F.mul X Y).hom (T.rect a b)) = _
  rewrite [← P.map_hom_map _ _ (mul_wr F f Y), h.left]
  rfl

end OAI.NumberTheory.Langlands.TensorPP
