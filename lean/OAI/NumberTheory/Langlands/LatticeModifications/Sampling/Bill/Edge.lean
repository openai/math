module

public import OAI.NumberTheory.Langlands.AG.AbsBox
public import OAI.NumberTheory.Langlands.AG.ChowPoint
public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill

/-! ## Edge -/

@[expose] public noncomputable section

open AG Space CategoryTheory

variable {k : Type} [Field k] {A B Z : Space k} {u : Z ⟶ A} {v : Z ⟶ B}
  (s : Rect u v)

def row (a : pt k ⟶ A) : B ⟶ Z :=
  s.lift (toPt _ ≫ a) (𝟙 _) (Subsingleton.elim ..)

lemma row_square (a : pt k ⟶ A) : IsPullback (toPt _) (row s a) a u :=
  rect_factor s (IsPullback.id_vert _) (s.lift_fst ..).symm (s.lift_snd ..)

variable {X W : Space k} {i : W ⟶ X} {f : X ⟶ Z} {a : pt k ⟶ A}

lemma row_base (t : IsPullback (toPt _) i a (f ≫ u)) :
    IsPullback (i ≫ f ≫ v) i (row s a) f := by
  apply IsPullback.of_right _ _ (row_square s a)
  · exact t
  apply s.hom_ext
  · rw [Category.assoc, ← (row_square s a).w, ← Category.assoc, Category.assoc i f]
    exact t.w
  · rw [Category.assoc, row, s.lift_snd, Category.comp_id, Category.assoc]

variable [ChowBM k] [Biv (Space k)]

def needle (α : AbsOp A) (a : pt k ⟶ A) : Op a :=
  α.divide (Subsingleton.elim ..) (Op.unit _)

variable {α : AbsOp A} {d : ℤ}

lemma section_rep (a : pt k ⟶ A) (hr : BRep (toPt A)) : BRep a :=
  hr.of_section (Subsingleton.elim ..)

lemma pierce (ha : α.Strong d) (a : pt k ⟶ A) : α.chain (needle α a) = Op.unit _ :=
  ha.then_divide (section_rep _ ha.rep) _ _

variable (β : AbsOp B)

lemma row_mass (ha : α.Strong d) (hb : BRep (toPt B)) :
    (boxOp s α β).chain ((needle α a).base (row_square s a)) = β := by
  have r : Rect (toPt B) (𝟙 B) := IsPullback.id_vert _
  rw [← boxOp_left s r α β ha.rep hb _ (section_rep _ ha.rep)
      (row_square s a).w (s.lift_snd ..), pierce ha]
  unfold boxOp Op.chain
  rw [show β.base r.flip = β from β.base_id]
  exact Op.unit_thenAs _ hb

lemma row_needle (t : IsPullback (toPt _) i a (f ≫ u)) :
    (needle α a).base t = ((needle α a).base (row_square s a)).base (row_base s t) :=
  (Op.base_base ..).symm

variable [Orientation k] [FlatBasic k]

lemma pin_side (ha : α.Strong d) (hb : BRep (toPt B))
    {n} (hf : BFlat f n) (t : IsPullback (toPt _) i a (f ≫ u)) :
    ((boxOp s α β).chain (flatOp f)).chain ((needle α a).base t) =
      β.chain (flatOp (i ≫ f ≫ v)) := by
  have r := row_base s t
  have rz : BRep (toPt Z) := (hb.base s.flip).comp ha.rep
  have ra := section_rep a ha.rep
  have rb := ra.base (row_square s a)
  rw [Op.chain_assoc _ _ _ rz hf.rep (ra.base t) rfl, row_needle s t,
    Op.interchange _ _ rb hf.rep r r.w rfl, flatOp_base hf,
    ← Op.chain_assoc _ _ _ rz rb (hf.rep.base r.flip) r.w, row_mass s _ ha hb]

end

/-! ## Knot -/

/-! Keep track of isolation together with local degree in flags of cuts. -/

@[expose] public noncomputable section

open AG Space CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)]
  {X W Y V : Space k}

def Knot (f : X ⟶ Y) (x : pt k ⟶ X) (z : CH X) (b : CH Y) (q : ℚ) : Prop :=
  IsolatedAt f x ∧ localDegree f x z b = q

variable [LocalDegreeAPI k] [Good X] [Good W] [Good Y] [Good V]
  {f : X ⟶ Y} {x : pt k ⟶ X} {b : CH Y} {m : ℤ}

lemma knot_base {g : V ⟶ Y} {l : W ⟶ X} {p : W ⟶ V}
    (s : IsPullback p l g f) (α : Op g)
    (hb : Duality b m) {c : CH V} {n : ℤ} (hc : Duality c n) (h : α.eval b = c)
    (w : pt k ⟶ W) (hw : w ≫ l = x) (z : CH X) (q) :
    Knot f x z b q ↔ Knot p w ((α.base s).eval z) c q := by
  subst c x
  unfold Knot
  rw [← LocalDegreeAPI.isolated_base s.flip]
  apply and_congr_right
  intro hw
  rw [Op.base_eval, localDegree_base s.flip hw _ hb _ hc]

variable [ChowPointAPI k]

lemma knot_needle {a : pt k ⟶ Y} {l : W ⟶ X} {α : AbsOp Y}
    (s : IsPullback (toPt _) l a f) (ha : α.Strong m)
    (w : pt k ⟶ W) (hw : w ≫ l = x) (z : CH X) (q) :
    Knot f x z (α.eval (ptClass _)) q ↔
      Knot (toPt _) w (((needle α a).base s).eval z) (ptClass _) q := by
  refine knot_base s _ ((pt_duality k).strong ha) (pt_duality k) ?_ w hw z q
  rw [← Op.thenAs_eval _ _ (show _ = toPt _ from Subsingleton.elim ..) (section_rep _ ha.rep)]
  exact (congrArg (fun f => f.eval (ptClass _)) (pierce ha a)).trans (Op.unit_eval _)

variable {A : Space k}

lemma knot_row {u : Y ⟶ A} {v : Y ⟶ V} {α : AbsOp A} {β : AbsOp V}
    {l : W ⟶ X} {a : pt k ⟶ A} (s : Rect u v)
    (t : IsPullback (toPt _) l a (f ≫ u)) (ha : α.Strong m) {n} (hb : β.Strong n)
    (w : pt k ⟶ W) (hw : w ≫ l = x) (z : CH X) (q) :
    Knot f x z ((boxOp s α β).eval (ptClass _)) q ↔
      Knot (l ≫ f ≫ v) w (((needle α a).base t).eval z) (β.eval (ptClass _)) q := by
  have hp : (boxOp s α β).Strong _ := ha.thenAs (hb.base _) _
  rw [row_needle s t]
  refine knot_base (row_base s t) _ ((pt_duality k).strong hp)
    ((pt_duality k).strong hb) ?_ w hw z q
  rw [← Op.thenAs_eval _ _ (show _ = toPt _ from Subsingleton.elim ..)
    ((section_rep _ ha.rep).base (row_square s a))]
  exact congrArg (fun g => g.eval (ptClass _)) (row_mass (a := a) s β ha hb.rep)

end

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill
