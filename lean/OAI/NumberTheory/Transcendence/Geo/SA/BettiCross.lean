module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiPull
public import OAI.NumberTheory.Transcendence.Eff.Pairing
public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossS

/-! # Effective cup and cross operations -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective.BettiEff
open Betti


@[effect] lemma cup_eff [ESABase] :
    Can (BSpace X, BCoef A B C, getE (0 : C) ⟶ₑ
      INPUT p : A →+ B →+ C, getE (cup X p)) := by
  eff_intro' X A B C p i j k h x y
  subst k
  eff_destruct! i with [a] [a]
  swap
  · eff_intro _
    eff_change getE (0 : C)
    eff
  eff_destruct! j with [b] [b]
  swap
  · eff_intro _
    eff_change getE (0 : C)
    eff
  eff_intro (s,hs)
  change C(simplex (a+b),X) at s
  eff_change getE s at hs
  eff_change getE (p
    (Betti.eval a rfl x (s.comp (simplexMap fun i => ⟨i.val, by omega⟩)))
    (Betti.eval b rfl y (s.comp (simplexMap fun i => ⟨a+i.val, by omega⟩))))
  eff

local macro "CRing " R:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) [CommRing $R] [ERep $R], ringOps $R ⟶ₑ $t)

instance (priority := low) tensorRep {C : Type*} [Category* C] [MonoidalCategory C]
    (X Y : Cell C) [ERep X.ι] [ERep Y.ι] : ERep (X ⊗ Y).ι :=
  (inferInstance : ERep (X.ι × Y.ι))

section
variable [ESABase]

@[effect] lemma pullH_eff :
    Can (BSpace X Y, BRing R, INPUT (f : C(X,Y)) (i : ℤ), getE (pullH R f i)) := by
  unfold Betti.pullH
  eff

@[effect] lemma cupMul_eff :
    Can (BSpace X, BRing R, ringOps R ⟶ₑ getE (cupMul X R)) := by
  eff_intro' X R +_
  unfold Betti.cupMul
  eff_apply cup_eff
  · eff
  · eff_change getE (fun x y : R => x*y)
    eff

@[effect] lemma cupH_eff :
    Can (BSpace X, CRing R, INPUT i j k : ℤ,
      ALL h : i+j=k, getE (cupH (X := X) (R := R) h)) := by
  unfold Betti.cupH
  eff


@[effect] lemma cross_eff :
    Can (BDiag C F, ALL [CartesianMonoidalCategory C]
          (X Y : C) [SACode (F.obj X)] [SACode (F.obj Y)] [SACode (F.obj (X ⊗ Y))],
      BRing R, ringOps R ⟶ₑ getE (F.map (fst X Y)) ⟶ₑ getE (F.map (snd X Y)) ⟶ₑ
        getE (show Cx.Pairing (cochain R (F.obj X)) (cochain R (F.obj Y))
          (cochain R (F.obj (X ⊗ Y))) from (cross F R).app X Y)) := by
  eff_intro' C F X Y R +_ +_ +_
  rw [cross_app]
  eff

@[effect] lemma crossS_eff :
    Can (BDiag C F, ALL [CartesianMonoidalCategory C], BCell C F X Y,
      ALL [∀ c, SACode (F.obj ((X ⊗ Y).X c))],
        getE X.deg ⟶ₑ getE Y.deg ⟶ₑ
        (INPUT a b,
          getE (show F.obj ((X ⊗ Y).X (a,b)) ⟶ _ from F.map (fst (X.X a) (Y.X b))) ∧ₑ
          getE (show F.obj ((X ⊗ Y).X (a,b)) ⟶ _ from F.map (snd (X.X a) (Y.X b)))) ⟶ₑ
        CRing R, INPUT i j k : ℤ, ALL h : i+j=k, getE (Cell.crossS (X := X) (Y := Y) F R h)) := by
  unfold Cell.crossS
  eff (full)

end

instance tensorCellRep {R : Type} [CommRing R]
    (A B : Cell (SchFT R)) [CellRep A] [CellRep B] :
    CellRep (A ⊗ B) :=
  (inferInstance : CellRep (A.prodCell B))

lemma tensorCellData [CellAPI] : Can (ERING R, ECELL R X Y, cellData (X ⊗ Y)) :=
  CellAPI.prod

section
attribute [local irreducible] cellData
attribute [effect] tensorCellData
end

@[effect] lemma crossB_eff [AnSA] [FullMapAPI] [SchAPI] :
    Can (ERING R, ECELL R X Y, ALL s : (Sp R).pt ℂ, CRing K,
      INPUT i j k : ℤ, ALL h : i+j=k, getE (Cell.crossB (X := X) (Y := Y) s K h)) := by
  eff_intro' R X Y s K i j k h
  unfold Cell.crossB
  eff_apply crossS_eff
  · eff
  · eff
  · eff_intro a b
    eff_change getE ((SFT.anFunctor s).map ((X.X a).fst (Y.X b))) ∧ₑ
      getE ((SFT.anFunctor s).map ((X.X a).snd (Y.X b)))
    eff
  all_goals eff


end OAI.NumberTheory.Transcendence.Effective.BettiEff
