module

public import OAI.NumberTheory.Langlands.TensorInsert
import OAI.NumberTheory.Langlands.CylAction.Valid.InsertLaws
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-! Position insertion for predicates. -/

public section

namespace OAI.NumberTheory.Langlands.TensorPP

open scoped Ac

variable {C : Ac} [Tensor C]
variable {α β : Type*} {X Y Z : Ctx α}

theorem Compat.insert {P Q : RawPP C} {T : TensorPP P} {U : TensorPP Q} {m : P.Hom Q}
    (h : T.Compat U m) (e : X.Emb Y) (L : α → C) (a : P.pred (X.eval L)) :
    m (T.insert e L a) = U.insert e L (m a) := by
  unfold TensorPP.insert CylAction.insert action
  rw [m.app_map, h]

variable {P : PP C} (T : TensorPP P.toRawPP)

theorem valid : T.action.Valid where
  refl := P.map_aid
  trans f g a := P.map_seq f.hom g.hom a
  natural f g a := T.map_cyl f.hom g a
  assoc := T.cyl_assoc
  unit := T.cyl_unit

theorem insert_eq {e : X.Emb Y} (s : e.Split) (L : α → C) (a : P.pred (X.eval L)) :
    T.insert e L a = P.map (s.iso.coh L).hom (T.cyl (s.rest.eval L) a) :=
  T.valid.insert_eq s L a

theorem insert_inl (X Y : Ctx α) (L : α → C) (a : P.pred (X.eval L)) :
    T.insert (.inl X Y) L a = T.cyl (Y.eval L) a :=
  T.valid.insert_inl X Y L a

theorem insert_inr (X Y : Ctx α) (L : α → C) (a : P.pred (Y.eval L)) :
    T.insert (.inr X Y) L a = T.lcyl (X.eval L) a :=
  T.valid.insert_inr X Y L a

theorem insert_iso (e : X.Iso Y) (L : α → C) (a : P.pred (X.eval L)) :
    T.insert e.emb L a = P.map (e.coh L).hom a :=
  T.valid.insert_iso e L a

theorem insert_refl (X : Ctx α) (L : α → C) (a : P.pred (X.eval L)) :
    T.insert (.refl X) L a = a :=
  T.valid.insert_refl X L a

theorem insert_trans (e : X.Emb Y) (f : Y.Emb Z) (L : α → C) (a : P.pred (X.eval L)) :
    T.insert (e.trans f) L a = T.insert f L (T.insert e L a) :=
  T.valid.insert_trans e f L a

theorem insert_relabel (e : X.Emb Y) (f : α → β) (L : β → C)
    (a : P.pred ((X.relabel f).eval L)) :
    T.insert (e.relabel f) L a = T.insert e (fun x => L (f x)) a :=
  T.valid.insert_relabel e f L a

variable (e : X.Emb Y) (L : α → C)

@[simp] theorem insert_top : T.insert e L ⊤ = ⊤ := by
  rw [T.insert_eq e.split, T.cyl_top, P.map_hom_top]

@[simp] theorem insert_bot : T.insert e L ⊥ = ⊥ := by
  rw [T.insert_eq e.split, T.cyl_bot, P.map_bot]

@[simp] theorem insert_sup (a b : P.pred (X.eval L)) :
    T.insert e L (a ⊔ b) = T.insert e L a ⊔ T.insert e L b := by
  rw [T.insert_eq e.split, T.cyl_sup, P.map_sup]
  rfl

@[simp] theorem insert_inf (a b : P.pred (X.eval L)) :
    T.insert e L (a ⊓ b) = T.insert e L a ⊓ T.insert e L b := by
  rw [T.insert_eq e.split, T.cyl_inf, P.map_hom_inf]
  rfl

theorem insert_mono : Monotone (T.insert e L) :=
  fun _ _ h => P.map_mono _ (T.cyl_mono _ h)

/-- Joint insertion on disjoint positions is insertion of the rectangle. -/
theorem insert_join (f : Z.Emb Y) (h : e.Disjoint f)
    (a : P.pred (X.eval L)) (b : P.pred (Z.eval L)) :
    T.insert (e.join f h) L (T.rect a b) =
      T.insert e L a ⊓ T.insert f L b := by
  rw [rect, ← T.insert_inl X Z L, ← T.insert_inr X Z L, T.insert_inf,
    ← T.insert_trans, ← T.insert_trans]
  rfl

end OAI.NumberTheory.Langlands.TensorPP
