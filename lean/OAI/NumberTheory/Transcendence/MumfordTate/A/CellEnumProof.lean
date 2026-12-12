module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellBasicEff
import OAI.NumberTheory.Transcendence.Eff.Finsets

/-!
# Enumerating cells

First enumerate the simple index types `SIndex`, i.e., arbitrary finite types
in which elements are presented by labels in `Fin n`. In computational
terms, enumeration slot n just gives `Fin n`; the formal point to check is
that the same slot serves simultaneously for all copies.

Then for a general category with enumeration, composition and semidecidable
equality of arrows we enumerate cells, by positive tests on finite matrices.
We allow the objects to be presented in frames (`D` indexes the displays).
Three instances: small finite categories, schemes, diagrams of schemes.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Effective

namespace CellEnumProof

open Cell

lemma index : Can (enumerate SIndex) := by
  eff_use fun n I => ∃ e : I ≃ Fin n, I.rep = .via e
  eff_split
  · eff_split
    · eff_intro n
      eff_via True
      · eff
      · exact propext (iff_of_true trivial ⟨.fin n, .refl _, rfl⟩)
    eff_intro n I h
    obtain ⟨e, he⟩ := h
    eff_change finData I
    eff_have : getE e.symm
    · eff_change getE ⇑e.symm ∧ₑ getE ⇑e
      eff_split
      · eff_intro j
        rw [he]
        eff_change getE (e (e.symm j))
        rw [e.apply_symm_apply]
        eff
      · rw [he]
        eff_intro (i, h)
        eff_apply h
    eff_apply can_finData_transfer (Fin n) I e.symm <;> eff
  · exact fun I => I.simple

/-- Given degrees and vertices, validity of a formal cell differential. -/
@[expose] def ValidD {C : Type*} [Category.{0} C] {ι : Type} [Fintype ι]
    (deg : ι → ℤ) (X : ι → C) (d : ∀ i j, X i ⟶ℤ X j) : Prop :=
  (∀ i j, deg i ≠ deg j + 1 → d i j = 0) ∧
  (∀ i k, ∑ j, ZArrow.comp (d i j) (d j k) = 0)

/-- Cells presented in D-frames. -/
abbrev Code {C : Type*} [Category.{0} C] {D : Type*} (obj : D → C) :=
  (I : SIndex) × (X : I → D) × (deg : I → ℤ) ×
    { d // ValidD deg (fun i => obj (X i)) d }

@[expose] def cell {C : Type*} [Category.{0} C] {D : Type*} {obj : D → C}
    (c : Code obj) : Cell C :=
  { ι := c.1
    deg := c.2.2.1
    X := fun i => obj (c.2.1 i)
    d := c.2.2.2.val
    d_deg := c.2.2.2.property.1
    dd := c.2.2.2.property.2 }

/-- Validity of a formal matrix morphism. -/
@[expose] def ValidHom {C : Type*} [Category.{0} C]
    (A B : Cell C) (f : ∀ i j, A.X i ⟶ℤ B.X j) : Prop :=
  (∀ i j, A.deg i ≠ B.deg j → f i j = 0) ∧
  (∀ i k, ∑ j, ZArrow.comp (f i j) (B.d j k) = ∑ j, ZArrow.comp (A.d i j) (f j k))

variable [FreeAbAPI]

@[effect] lemma validD :
    Can (ALL (C : Type*) [Category.{0} C] (ι : Type) [Fintype ι] [ERep ι] (X : ι → C)
        [∀ i j, ERep (X i ⟶ X j)],
      finData ι ⟶ₑ
      (INPUT i j, semiEqE (X i ⟶ X j)) ⟶ₑ
      (INPUT (i j k : ι) (f : X i ⟶ X j) (g : X j ⟶ X k), getE (f ≫ g)) ⟶ₑ
      INPUT deg d, semi (ValidD deg X d)) := by
  unfold ValidD
  eff

lemma codes :
    Can (ALL (C : Type*) [Category.{0} C] (D : Type*) [ERep D] (obj : D → C)
        [∀ x y, ERep (obj x ⟶ obj y)],
      enumerate D ⟶ₑ
      (INPUT x y, enumerate (obj x ⟶ obj y)) ⟶ₑ
      (INPUT x y, semiEqE (obj x ⟶ obj y)) ⟶ₑ
      (INPUT (x y z : D) (f : obj x ⟶ obj y) (g : obj y ⟶ obj z), getE (f ≫ g)) ⟶ₑ
      enumerate (Code obj)) := by
  unfold Code
  eff [index]

local macro "HOM " A:ident ppSpace B:ident ", " t:term : term =>
  `(ALL (C : Type*) [Category.{0} C]
      ($A:ident $B:ident : Cell C) [ERep ($A).ι] [ERep ($B).ι]
      [∀ i j, ERep (($A).X i ⟶ ($A).X j)]
      [∀ i j, ERep (($A).X i ⟶ ($B).X j)]
      [∀ i j, ERep (($B).X i ⟶ ($B).X j)],
    finData ($A).ι ⟶ₑ finData ($B).ι ⟶ₑ getE ($A).deg ⟶ₑ
    getE ($B).deg ⟶ₑ getE ($A).d ⟶ₑ getE ($B).d ⟶ₑ
    (INPUT i j, semiEqE (($A).X i ⟶ ($B).X j)) ⟶ₑ
    (INPUT i j k, INPUT (f : ($A).X i ⟶ ($A).X j) (g : ($A).X j ⟶ ($B).X k), getE (f ≫ g)) ⟶ₑ
    (INPUT i j k, INPUT (f : ($A).X i ⟶ ($B).X j) (g : ($B).X j ⟶ ($B).X k), getE (f ≫ g)) ⟶ₑ
    $t)

@[effect] lemma validHom :
    Can (HOM A B, INPUT f, semi (ValidHom A B f)) := by
  unfold ValidHom
  eff

lemma hom :
    Can (HOM A B, (INPUT i j, enumerate (A.X i ⟶ B.X j)) ⟶ₑ enumerate (A ⟶ B)) := by
  eff_intro _ _ A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  eff_apply can_enum_surj { f // ValidHom A B f } (A ⟶ B)
    (fun f => ⟨f.val, f.property.1, f.property.2⟩)
    (fun f => ⟨⟨f.f, f.f_deg, f.comm⟩, rfl⟩)
  all_goals eff

lemma idxCells : Can (ECAT J, enumerate (SIdxCell J)) := by
  eff_intro J _ _ _ _
  eff_apply can_enum_surj (Code (fun x : J => x)) (SIdxCell J)
    (fun c => { obj := cell c, rep := c.1.rep, simple := c.1.simple })
  · rintro ⟨⟨A, _⟩, h⟩
    exact ⟨⟨.mk A.ι h, A.X, A.deg, A.d, A.d_deg, A.dd⟩, rfl⟩
  · eff_apply codes <;> eff
  · eff_intro (c, h)
    eff_apply h

lemma idxHom : Can (ECAT J, EIDXCELL J A B, enumerate (A ⟶ B)) := by
  eff [hom]

theorem assemblyStepCellEnum [AGBasic] : CellEnum where
  index := index
  simple A := CellRep.exists_simple_of_frames A fun _ => inferInstance
  cells := by
    eff_intro R _ _ _ _
    eff_apply can_enum_surj (Code (DSch.obj (R := R))) (SCell R)
      (fun c => { obj := cell c
                  rep := { toIndexRep := c.1.rep, frame := fun i => (c.2.1 i).frame }
                  simple := c.1.simple })
    · rintro ⟨⟨A, _⟩, h⟩
      exact ⟨⟨.mk A.ι h, (fun i => display (A.X i)), A.deg, A.d, A.d_deg, A.dd⟩, rfl⟩
    · eff_apply codes <;> eff
    · eff_intro (c, h)
      eff_apply h
  hom := by eff [hom]

theorem assemblyStepDiagCellEnum [AGBasic] : DiagCellEnum where
  simple A := DiagCellRep.exists_simple_of_frames A fun _ _ => inferInstance
  cells := by
    eff_intro J _ _ _ R _ _ _ _ _
    eff_apply can_enum_surj (Code (DDiagram.obj (J := J) (R := R))) (SDiagCell J R)
      (fun c => { obj := cell c
                  rep := { toIndexRep := c.1.rep, frame := fun i => (c.2.1 i).frame }
                  simple := c.1.simple })
    · rintro ⟨⟨A, _⟩, h⟩
      exact ⟨⟨.mk A.ι h, (fun i => displayDiagram (A.X i)), A.deg, A.d, A.d_deg, A.dd⟩, rfl⟩
    · eff_apply codes <;> eff
    · eff_intro (c, h)
      eff_apply h
  hom := by eff [hom]

end CellEnumProof
end OAI.NumberTheory.Transcendence.Effective
