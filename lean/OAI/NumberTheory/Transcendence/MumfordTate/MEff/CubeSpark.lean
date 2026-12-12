module

public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.ShellEff
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.EffCube
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkShines

/-! # Semidecision for cubical shell classes -/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.Effective.ShellEff

open Betti Geo BettiRel MumfordTate.M Cell
open scoped BettiEff CubeEff

local instance cubeTopCellCode {ι : Type} [LinearOrder ι] [Fintype ι]
    (D : Cube ι ⥤ TopCat.{0}) [code : ∀ a, SACode (D.obj a)] :
    ∀ a, SACode (onTop.obj ((Cube.cell D).X a)) := fun a => code a

local instance cubeCellRep {ι : Type} [LinearOrder ι] [Fintype ι] [ERep ι]
    {C : Type*} [Category* C] (D : Cube ι ⥤ C) (F : C ⥤ TopCat.{0})
    [code : ∀ a, SACode (F.obj (D.obj a))] :
    ∀ j, ERep (((Cube.cell D).CS F ℤ).E j) := by
  letI termRep (a : (Cube.cell D).ι) (q : ℤ) :
      ERep (((via F ℤ).obj (op ((Cube.cell D).X a))).E q) := by
    letI : SACode (F.obj (D.obj a)) := code a
    exact BettiEff.repViaTerm F (D.obj a) ℤ q
  exact fun j => repCellCoh (Cube.cell D) (via F ℤ) j

local instance cubeTopCellRep {ι : Type} [LinearOrder ι] [Fintype ι] [ERep ι]
    (D : Cube ι ⥤ TopCat.{0}) [code : ∀ a, SACode (D.obj a)] :
    ∀ j, ERep (((Cube.cell D).CS onTop ℤ).E j) := by
  letI : ∀ a, SACode (onTop.obj (D.obj a)) := code
  exact cubeCellRep D onTop

local instance compCode {ι : Type} {C : Type*} [Category* C] (D : Cube ι ⥤ C)
    (F : C ⥤ TopCat.{0}) [code : ∀ a, SACode (F.obj (D.obj a))] :
    ∀ a, SACode ((D ⋙ F).obj a) := code

section

local macro "SHELL " i:ident ppSpace D:ident ppSpace r:ident ppSpace S:ident ", " t:term : term =>
  `(AXES $i, ALL ($D:ident : Cube $i ⥤ TopCat.{0})
      [∀ a, SACoord (($D).obj a)] [∀ a, SACode (($D).obj a)],
      (INPUT a, spaceData (($D).obj a) ∧ₑ getE (($D).map (Cube.stop a))) ⟶ₑ
      INPUT $r:ident : ℕ, ALL $S:ident : CubeShell $r $D, getE ($S).shell ⟶ₑ $t)

variable [ESATheory] [CellAPI]

private lemma pairMap :
    Can (SHELL i D r S, cellSAMap onTop S.pairMap) := by
  eff_intro' i D r S a b
  change Cube i at a
  change Unit ⊕ Unit at b
  unfold CubeShell.pairMap
  eff_cases h : a.unop.Nonempty
  · eff
  · let v : Cube.Punct i := ⟨a,h⟩
    let f := (S.factors.all v).choose
    have hf := (S.factors.all v).choose_spec
    eff_have : getE f
    · eff_change esa (fun x => (f.hom x).val)
      eff_change esa (fun x => (f ≫ S.j).hom x)
      rw [show f ≫ S.j = D.map (Cube.stop a) from hf]
      eff_change getE (D.map (Cube.stop a))
      eff
    eff_destruct! b with [_] [_]
    · rw [Cube.toPair_inl _ _ _ v f hf]; eff
    · rw [Cube.toPair_inr _ _ _ v]; eff
  · obtain rfl : a = Cube.empty := unop_injective (Finset.not_nonempty_iff_eq_empty.mp h)
    eff_destruct! b with [_] [_]
    · rw [Cube.toPair_empty_inl]; eff
    · rw [Cube.toPair_empty_inr]; eff

variable [BettiCompute]

private lemma viaShell :
    Can (SHELL i D r S,
      INPUT a : Shell.Seed (cochains ℤ),
      ALL P : (Cube.cell D).HS onTop ℤ r → Prop,
        (INPUT x, semi (P x)) ⟶ₑ
        semi (∃ y, S.shell.IsClass (cochains ℤ) a (pairS onTop ℤ r S.j y) ∧
          P (pullS onTop ℤ r S.pairMap y))) := by
  eff_intro' i D r S a P
  eff_have := pairMap i D r S
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_have : finData (pair S.j).ι
  · eff_change finData (Unit ⊕ Unit)
    eff
  eff_have : getE S.j
  · unfold CubeShell.j
    eff
  eff (full) [isClass]

end

section

variable {ι : Type} [LinearOrder ι] [Fintype ι] {C : Type*} [Category* C]
    (D : Cube ι ⥤ C) (F : C ⥤ TopCat.{0})

private def routeCx :
    (Cube.cell (D ⋙ F)).CS onTop ℤ ⟶ₖ (Cube.cell D).CS F ℤ :=
  Cx.Hom.comp ((Cube.baseCell ι).cohMapIso D (via F ℤ)).inv
    ((Cube.baseCell ι).cohMapIso (D ⋙ F) (cochains ℤ)).hom

private def route (i : ℤ) :
    (Cube.cell (D ⋙ F)).HS onTop ℤ i →+ (Cube.cell D).HS F ℤ i :=
  (routeCx D F).H i

private lemma route_eq (i : ℤ) (x) :
    route D F i x =
      (onCube D (via F ℤ) i).symm (onCube (D ⋙ F) (cochains ℤ) i x) := by
  unfold route routeCx
  rw [Cx.Hom.comp_H]
  rfl

private lemma mark_iff {r : ℕ} (S : CubeShell r (D ⋙ F)) (a)
    (x : (Cube.cell D).HS F ℤ r) :
    S.IsMark (cochains ℤ) a (onCube D (via F ℤ) r x) ↔
    ∃ y, S.shell.IsClass (cochains ℤ) a (pairS onTop ℤ r S.j y) ∧
      route D F r (pullS onTop ℤ r S.pairMap y) = x := by
  unfold CubeShell.IsMark CubeShell.includePair
  simp only [route_eq, AddEquiv.symm_apply_eq, Cx.Hom.comp_H]
  rfl

end


local macro "PARAM " i:ident ppSpace C:ident ppSpace F:ident ppSpace D:ident ", " t:term : term =>
  `(AXES $i, BDiag $C $F, ALL ($D:ident : Cube $i ⥤ $C)
      [∀ a, SACode (($F).obj (($D).obj a))], $t)

private lemma can_route :
    Can (PARAM i C F D, INPUT j, getE (route D F j)) := by
  eff_intro' i C F D j
  eff_have : getE (routeCx D F)
  · eff_intro _ (_,h)
    eff_apply h
  unfold route
  eff

lemma mark [ESATheory] [CellAPI] [BettiCompute] :
    Can (PARAM i C F D, ALL [∀ a, SACoord (F.obj (D.obj a))],
      (INPUT v, spaceData (F.obj (D.obj v)) ∧ₑ getE (F.map (D.map (Cube.stop v)))) ⟶ₑ
      INPUT r : ℕ, ALL S : CubeShell r (D ⋙ F), getE S.shell ⟶ₑ
      semiEqE ((Cube.cell D).HS F ℤ r) ⟶ₑ
      INPUT (a : Shell.Seed (cochains ℤ)) (x : (Cube.cell D).HS F ℤ r),
      semi (S.IsMark (cochains ℤ) a (onCube D (via F ℤ) r x))) := by
  eff_intro' i C F D +hD r S a x
  let : ∀ a, SACoord ((D ⋙ F).obj a) :=
    ‹∀ a : Cube i, SACoord (F.obj (D.obj a))›
  eff_change (INPUT v, spaceData ((D ⋙ F).obj v) ∧ₑ getE ((D ⋙ F).map (Cube.stop v))) at hD
  rw [mark_iff]
  eff_apply viaShell i (D ⋙ F) r S a (fun y => route D F r y = x)
  all_goals eff (full) [can_route]

end OAI.NumberTheory.Transcendence.Effective.ShellEff
