module

public import OAI.NumberTheory.Langlands.LabelUltra

/-!
# Seeing a label kit inside an ultraproduct

`E : LabLens F K`. Intended abstraction for two situations:

* The main one: the ultraproduct kit itself (`F.lens`).
* Testing a fixed finite label in an ultraproduct of finite-label kits
  (`UFrame.fixedLens`, see `UFrame.FixedLens` file).

The label `A : Lab K` corresponds to `E.seq A` with
a class map `(E.mirror A).cls`. In each example, the sequence of a product label
is *definitionally* the product sequence. Hence users in concrete situations
rarely need to mention cursors:

* If abstracting over lenses, we allow an extra index on a label, a "cursor"
  `c : E.Cursor A`, specifying the sequence `c.seq` (with proof of equality to
  `E.seq A`). Then `c.prod d` on a product label gives the product sequence
  definitionally rather than propositionally.
* The primary cursor is `E.base A`; products of these are definitionally primary
  in both examples.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Lab Filter

variable {I : Type} {F : LabelFamily I} {K : LabelKit}

/-- View a kit through an ultraproduct label kit. Products must agree by equality. -/
structure LabLens (F : LabelFamily I) (K : LabelKit) where
  mirror : (A : Lab K) → F.LabRep A
  unit : mirror K.unit = .unit F
  prod (A B : Lab K) : mirror (A.prod B) = (mirror A).prod (mirror B)
  map {A B : Lab K} (f : Map A B) : F.kit.test (mirror A) (mirror B) f

namespace LabLens

variable (E : LabLens F K)

/-- Sequence used to see the label. -/
abbrev seq (A : Lab K) := (E.mirror A).seq

/-- Cursor on a label. -/
structure Cursor (A : Lab K) where
  seq : (i : I) → Lab (F.K i)
  eq : seq = E.seq A

/-- Primary cursor. -/
abbrev base (A : Lab K) : E.Cursor A := ⟨_, rfl⟩

namespace Cursor

abbrev unit : E.Cursor K.unit :=
  ⟨fun i => (F.K i).unit, by rw [LabLens.seq, E.unit]⟩

variable {E} {A B : Lab K} (c : E.Cursor A) (d : E.Cursor B)

lemma eq_base : c = E.base A := by
  rcases c with ⟨_, rfl⟩
  rfl

instance : Subsingleton (E.Cursor A) :=
  ⟨fun x y => x.eq_base.trans y.eq_base.symm⟩

abbrev prod : E.Cursor (A.prod B) :=
  ⟨fun i => (c.seq i).prod (d.seq i), by rw [LabLens.seq, E.prod, c.eq, d.eq]⟩

/-- Class map for this cursor. -/
abbrev cls : ((i : I) → c.seq i) → A :=
  c.eq.symm ▸ ((E.mirror A).cls : ((i : I) → E.seq A i) → A)

/-- Label representation for this cursor. -/
abbrev represents : F.LabRep A where
  seq := c.seq
  cls := c.cls
  ok := by rw [c.eq]; exact (E.mirror A).ok
  surj := by rw [c.eq_base]; exact (E.mirror A).surj
  eq_iff := by
    rw [c.eq_base]
    exact fun {_ _} => (E.mirror A).eq_iff

lemma represents_eq : c.represents = E.mirror A := by rw [c.eq_base]

/-- The corresponding ultraproduct-kit label. -/
abbrev lab : Lab F.kit := ⟨A, c.represents⟩

lemma isMap (f : Map A B) : c.lab.IsMap d.lab f := by
  rw [c.eq_base, d.eq_base]
  exact E.map f

abbrev map (f : Map A B) : Map c.lab d.lab :=
  ⟨f, c.isMap d f⟩

abbrev gate (e : Gate A B) : Gate c.lab d.lab :=
  ⟨e.toEquiv, c.isMap d e.toMap⟩

/-- Representatives for a raw function. -/
abbrev Reps (f : A → B) (g : (i : I) → c.seq i → d.seq i) : Prop :=
  c.lab.Reps d.lab f g

lemma lab_prod : (c.prod d).lab = c.lab.prod d.lab :=
  congrArg (Lab.mk (K := F.kit) (A.prod B)) <| by
    change (c.prod d).represents = c.represents.prod d.represents
    rw [represents_eq, represents_eq, represents_eq, E.prod]

lemma cls_prod (x) :
    (c.prod d).cls x = (c.cls (fun i => (x i).1), d.cls (fun i => (x i).2)) := by
  have aux {s : (i : I) → Lab (F.K i)}
      (a b : F.LabRep (A.prod B)) (ea : a.seq = s) (eb : b.seq = s) (h : a = b) :
      (ea ▸ a.cls : ((i : I) → s i) → A.prod B) = eb ▸ b.cls := by
    cases h; cases ea; rfl
  exact congrFun (aux (c.prod d).represents (c.represents.prod d.represents) rfl rfl (by
    rw [represents_eq, represents_eq, represents_eq, E.prod])) x

end Cursor

end LabLens

/-- The primary example of such a lens. -/
abbrev LabelFamily.lens (F : LabelFamily I) : LabLens F F.kit where
  mirror A := A.str
  unit := rfl
  prod _ _ := rfl
  map f := f.isMap

end OAI.NumberTheory.Langlands
