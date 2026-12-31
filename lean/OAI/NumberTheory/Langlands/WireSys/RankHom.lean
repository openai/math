module

public import OAI.NumberTheory.Langlands.RankPP.RankIso
public import OAI.NumberTheory.Langlands.IndepPair
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb

/-!
# Wire cylinders and embeddings as RankHoms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C)

/-- Extend on the right (cut on the left wire). -/
def rankCyl (Y : C) {X : C} : RankHom (S.pred X) (S.pred (X ⊗ₒ Y)) where
  toFun := S.ten.cyl Y
  map_sup' := S.ten.cyl_sup _
  map_inf' := S.ten.cyl_inf _
  map_top' := S.ten.cyl_top _
  map_bot' := S.ten.cyl_bot _
  scale := S.mass Y
  scale_nonneg := S.mass_nonneg Y
  rk_apply' x := (S.rk_cyl Y x).trans (mul_comm ..)

/-- Extend on the left (cut on the right wire). -/
def rankLCyl (X : C) {Y : C} : RankHom (S.pred Y) (S.pred (X ⊗ₒ Y)) where
  toBoundedLatticeHom :=
    ((S.rankIso (tBraid Y X)).comp (S.rankCyl X)).toBoundedLatticeHom
  scale := S.mass X
  scale_nonneg := S.mass_nonneg X
  rk_apply' x := by
    change rk (S.rankIso (tBraid Y X) (S.rankCyl X x)) = _
    rw [RankHom.rk_apply, RankHom.rk_apply, RankPP.rankIso_scale, one_mul]; rfl

@[simp] theorem rankCyl_apply (Y : C) {X : C} (p : S.pred X) :
    S.rankCyl Y p = S.ten.cyl Y p := rfl

@[simp] theorem rankLCyl_apply (X : C) {Y : C} (q : S.pred Y) :
    S.rankLCyl X q = S.ten.lcyl X q := rfl

@[simp] theorem rankCyl_scale (X Y : C) : (S.rankCyl Y (X := X)).scale = S.mass Y := rfl

@[simp] theorem rankLCyl_scale (X Y : C) : (S.rankLCyl X (Y := Y)).scale = S.mass X := rfl

section Independent
variable [S.Independent]

/-- Independent pair for tensoring two wires. -/
def pair (X Y : C) : IndepPair (S.pred X) (S.pred Y) (S.pred (X ⊗ₒ Y)) where
  left := (S.rankCyl Y).toBoundedLatticeHom
  right := (S.rankLCyl X).toBoundedLatticeHom
  rk_inf := S.rk_rect

@[simp] theorem pair_left_apply (X Y : C) (p : S.pred X) :
    (S.pair X Y).left p = S.ten.cyl Y p := rfl

@[simp] theorem pair_right_apply (X Y : C) (q : S.pred Y) :
    (S.pair X Y).right q = S.ten.lcyl X q := rfl

@[simp] theorem pair_rect (X Y : C) (p : S.pred X) (q : S.pred Y) :
    (S.pair X Y).rect p q = S.ten.rect p q := rfl

end Independent

namespace Emb
variable {S} {T : WireSys C} (f : S.Emb T)

/-- Embedding on a wire, as a rank-preserving homomorphism. -/
def rankHom (X : C) : RankHom (S.pred X) (T.pred X) where
  toFun := f.app
  map_sup' := f.app_sup
  map_inf' := f.app_inf
  map_top' := f.app_top
  map_bot' := f.app_bot
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := (f.rk_app x).trans (one_mul _).symm

@[simp] theorem rankHom_apply (X : C) (p : S.pred X) :
    f.rankHom X p = f p := rfl

@[simp] theorem rankHom_scale (X : C) : (f.rankHom X).scale = 1 := rfl

end Emb
end OAI.NumberTheory.Langlands.WireSys
