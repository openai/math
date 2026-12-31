module

public import OAI.NumberTheory.Langlands.Lens
public import OAI.NumberTheory.Langlands.UltraBasic
public import OAI.NumberTheory.Langlands.Groupoid
public import OAI.NumberTheory.Langlands.SG.SGMirror

/-!
# Label lenses mirror the gate groupoid
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LabLens

open Lab Filter
variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K}

namespace Cursor
variable {A B C D : Lab K} (a : E.Cursor A) (b : E.Cursor B) (c : E.Cursor C) (d : E.Cursor D)

def star (f : Gate A B) (i) : a.seq i → b.seq i :=
  (a.map b f.toMap).seq i

def Mark (f : Gate A B) (i) (g : Gate (a.seq i) (b.seq i)) : Prop :=
  (g : a.seq i → b.seq i) = a.star b f i

lemma reps_star (f : Gate A B) : a.Reps b f (a.star b f) :=
  (a.map b f.toMap).reps_seq

lemma cls_star (f : Gate A B) (x) : f (a.cls x) = b.cls (fun i => a.star b f i (x i)) :=
  a.reps_star b f x

lemma eq_star (f : Gate A B) (fs : ∀ i, a.seq i → b.seq i)
    (h : ∀ x, f (a.cls x) = b.cls (fun i => fs i (x i))) :
    ∀ᶠ i in F.U.f, fs i = a.star b f i :=
  (Lab.Reps.eq_iff (show a.Reps b f fs from h) (a.reps_star b f)).mp rfl


lemma mark_live (f : Gate A B) : ∀ᶠ i in F.U.f, ∃! g, a.Mark b f i g := by
  filter_upwards [(Lab.Reps.bijective_iff (a.reps_star b f)).mp f.toEquiv.bijective] with i h
  let g : Gate (a.seq i) (b.seq i) :=
    ⟨Equiv.ofBijective _ h, ((a.map b f.toMap).seq i).isMap⟩
  refine ⟨g, rfl, fun g' hg => Gate.ext fun x => congrFun hg x⟩

lemma mark_trans (f : Gate A B) (g : Gate B C) :
    ∀ᶠ i in F.U.f, ∀ h, a.Mark b f i h → ∀ k, b.Mark c g i k →
      a.Mark c (f.trans g) i (h.trans k) := by
  filter_upwards [a.eq_star c (f.trans g) (fun i x => b.star c g i (a.star b f i x)) (by
    intro x
    change g (f (a.cls x)) = _
    rw [a.cls_star b, b.cls_star c])] with i hi h hh k hk
  exact (congrArg₂ Function.comp hk hh).trans hi

lemma mark_tensor (f : Gate A B) (g : Gate C D) :
    ∀ᶠ i in F.U.f, ∀ h, a.Mark b f i h → ∀ k, c.Mark d g i k →
      (a.prod c).Mark (b.prod d) (f.prod g) i (h.prod k) := by
  filter_upwards [(a.prod c).eq_star (b.prod d) (f.prod g)
    (fun i => Prod.map (a.star b f i) (c.star d g i)) (by
      intro x
      rw [cls_prod, cls_prod]
      exact Prod.ext (a.cls_star b f _) (c.cls_star d g _))] with i hi h hh k hk
  exact (congrArg₂ Prod.map hh hk).trans hi

lemma mark_self : ∀ᶠ i in F.U.f, a.Mark a (.refl A) i (.refl _) :=
  a.eq_star a (.refl A) (fun _ => id) (fun _ => rfl)

lemma mark_assoc :
    ∀ᶠ i in F.U.f, ((a.prod b).prod c).Mark (a.prod (b.prod c)) (.assoc A B C)
      i (.assoc (a.seq i) (b.seq i) (c.seq i)) :=
  ((a.prod b).prod c).eq_star (a.prod (b.prod c)) (.assoc A B C)
    (fun i => Gate.assoc (a.seq i) (b.seq i) (c.seq i))
    (fun x => by simp only [cls_prod]; rfl)

lemma mark_swap :
    ∀ᶠ i in F.U.f, (a.prod b).Mark (b.prod a) (.swap A B) i (.swap (a.seq i) (b.seq i)) :=
  (a.prod b).eq_star (b.prod a) (.swap A B) (fun i => Gate.swap (a.seq i) (b.seq i))
    (fun x => by rw [cls_prod, cls_prod]; rfl)

lemma mark_unitProd :
    ∀ᶠ i in F.U.f, ((unit E).prod a).Mark a (.unitProd A) i (.unitProd (a.seq i)) :=
  ((unit E).prod a).eq_star a (.unitProd A) (fun i => Gate.unitProd (a.seq i))
    (fun x => by rw [cls_prod]; rfl)

lemma mark_prodUnit :
    ∀ᶠ i in F.U.f, (a.prod (unit E)).Mark a (.prodUnit A) i (.prodUnit (a.seq i)) :=
  (a.prod (unit E)).eq_star a (.prodUnit A) (fun i => Gate.prodUnit (a.seq i))
    (fun x => by rw [cls_prod]; rfl)

end Cursor

abbrev sgShape (E : LabLens F K) : SG.Shape (fun i => (F.K i).groupoid) K.groupoid where
  proj := E.seq
  unit := (Cursor.unit E).eq
  prod x y := ((E.base x).prod (E.base y)).eq

abbrev unCursor {A} (a : E.sgShape.Cursor A) : E.Cursor A := ⟨_, a.spec⟩

abbrev sgMirror (E : LabLens F K) : SG.Mirror F.U.ultra (fun i => (F.K i).groupoid) K.groupoid where
  S := E.sgShape
  Mark a b := (unCursor a).Mark (unCursor b)
  live a b := (unCursor a).mark_live (unCursor b)
  id a := (unCursor a).mark_self
  seq a b c := (unCursor a).mark_trans (unCursor b) (unCursor c)
  tensor a b c d := (unCursor a).mark_tensor (unCursor b) (unCursor c) (unCursor d)
  assoc a b c := (unCursor a).mark_assoc (unCursor b) (unCursor c)
  braid a b := (unCursor a).mark_swap (unCursor b)
  lUnit a := (unCursor a).mark_unitProd
  rUnit a := (unCursor a).mark_prodUnit

abbrev Cursor.sg {A} (a : E.Cursor A) : E.sgMirror.S.Cursor A := ⟨_, a.eq⟩

lemma sgMirror_mark {A B} (a : E.Cursor A) (b : E.Cursor B) (e : Gate A B) :
    ∃ f : ∀ i, Map (a.seq i) (b.seq i), a.Reps b e (fun i => f i) ∧
      ∀ᶠ i in F.U.f, ∃ g : Gate (a.seq i) (b.seq i), g.toMap = f i ∧
        E.sgMirror.Mark a.sg b.sg e i g := by
  refine ⟨(a.map b e.toMap).seq, a.reps_star b e, ?_⟩
  filter_upwards [a.mark_live b e] with i hi
  obtain ⟨g, hg⟩ := hi.exists
  exact ⟨g, Map.ext fun x => congrFun hg x, hg⟩

end OAI.NumberTheory.Langlands.LabLens
