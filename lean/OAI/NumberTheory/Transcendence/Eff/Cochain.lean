module

public import OAI.NumberTheory.Transcendence.Eff.Fiber
public import OAI.NumberTheory.Transcendence.Eff.Finsets
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellBasicEff

/-! # Effective cellular cochains -/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.Effective.CochainEff

open Cell

/-- Coefficient data requirement: represented terms at all cell vertices. -/
abbrev TermsRep {C : Type*} [Category* C] (A : Cell C) (P : Cᵒᵖ ⥤ Cx) :=
  ∀ i n, ERep ((P.obj (op (A.X i))).E n)

local instance repShiftIndices {C : Type*} [Category* C] (A : Cell C) [ERep A.ι] (s : ℤ) :
    ERep (A.shift s).ι :=
  inferInstanceAs (ERep A.ι)

local instance repShiftTerms {C : Type*} [Category* C] (A : Cell C) (P : Cᵒᵖ ⥤ Cx)
    [TermsRep A P] (s : ℤ) : TermsRep (A.shift s) P :=
  fun i n => inferInstanceAs (ERep ((P.obj (op (A.X i))).E n))

local instance repSingleIndices {C : Type*} [Category* C] (X : C) : ERep (Cell.single X).ι :=
  inferInstanceAs (ERep Unit)

local instance repSingleTerms {C : Type*} [Category* C] (X : C) (P : Cᵒᵖ ⥤ Cx)
    [∀ n, ERep ((P.obj (op X)).E n)] : TermsRep (Cell.single X) P :=
  fun _ n => inferInstanceAs (ERep ((P.obj (op X)).E n))

local macro "BASE " C:ident ppSpace P:ident As:(ppSpace ident)+ ", " t:term : term => do
  let b ← As.foldrM (init := t) fun A b =>
    `(ALL ($A:ident : Cell $C) [ERep (Cell.ι $A)] [TermsRep $A $P], $b)
  `(ALL ($C:ident : Type*) [Category* $C] ($P:ident : $Cᵒᵖ ⥤ Cx), $b)

@[effect] lemma val :
    Can (BASE C P A, ALL n, INPUT x : A.Cochain P n, getE x.val) := by
  eff_intro' C P A n (x,h)
  eff_apply h

@[effect] lemma mk :
    Can (BASE C P A, ALL n, INPUT v, ALL hv, getE (⟨v,hv⟩ : A.Cochain P n)) := by
  eff_intro' C P A n (v,h) hv
  eff_apply h

@[effect] lemma ev :
    Can (BASE C P A, ALL n, INPUT i q, getE (A.ev P n i q)) := by
  eff_intro' C P A n i q x
  rw [Cell.ev_apply]
  eff

@[effect] lemma add_ops :
    Can (BASE C P A,
      (INPUT i q, addGroupOps ((P.obj (op (A.X i))).E q)) ⟶ₑ
      ALL n, addGroupOps ((A.coh P).E n)) := by
  eff_intro' C P A n
  eff_split
  · eff_split
    · eff_intro i q
      rw [Cell.val_zero]
      eff
    · eff_intro x y i q
      rw [Cell.val_add]
      eff
  · eff_intro x i q
    rw [Cell.val_neg]
    eff

example :
    Can (BASE C P A,
      (INPUT i q, addGroupOps ((P.obj (op (A.X i))).E q)) ⟶ₑ
      ALL n, addGroupOps (A.Cochain P n)) := add_ops

@[effect] lemma smul_ops :
    Can (BASE C P A, ALL (R : Type*) [Ring R] [ERep R] [Cx.ScalarF R P],
      (INPUT i q, smulOps R ((P.obj (op (A.X i))).E q)) ⟶ₑ
      ALL n, smulOps R ((A.coh P).E n)) := by
  eff_intro' C P A R n r x i q
  rw [Cell.val_smul]
  eff

@[effect] lemma ops :
    Can (BASE C P A,
      finData A.ι ⟶ₑ getE A.deg ⟶ₑ
      (INPUT i, cxOps (P.obj (op (A.X i)))) ⟶ₑ
      (INPUT i j, getE (ZArrow.act P (A.d i j))) ⟶ₑ
      cxOps (A.coh P)) := by
  eff_intro' C P A +_ +_ +_ +_
  eff_split
  · eff
  · eff_intro n m h x i q
    rw [Cell.val_d]
    eff

@[effect] lemma pull :
    Can (BASE C P A B, ALL f : A ⟶ B,
      finData B.ι ⟶ₑ
      (INPUT i q, addGroupOps ((P.obj (op (A.X i))).E q)) ⟶ₑ
      (INPUT i j, getE (ZArrow.act P (f.f i j))) ⟶ₑ
      getE (Cell.pull P f)) := by
  eff_intro' C P A B f n x i q
  rw [Cell.val_pull]
  eff

/-- When each map is computable, so is action by a linear combination.
For small complexes and small hom types. -/
@[effect low] lemma act [FreeAbAPI] :
    Can (ALL (C : Type*) [Category.{0} C] (P : Cᵒᵖ ⥤ Cx.{0}) (X Y : C)
        [ERep (X ⟶ Y)] [∀ q, ERep ((P.obj (op X)).E q)]
        [∀ q, ERep ((P.obj (op Y)).E q)],
      (INPUT q, addGroupOps ((P.obj (op X)).E q)) ⟶ₑ
      (INPUT g : X ⟶ Y, getE (P.map g.op)) ⟶ₑ
      getE (ZArrow.act P (X := X) (Y := Y))) := by
  unfold ZArrow.act
  eff

@[effect] lemma cohNat :
    Can (BASE C P A, ALL (Q : Cᵒᵖ ⥤ Cx) [TermsRep A Q] (t : Cx.NatX P Q),
      (INPUT i, getE (t.app (op (A.X i)))) ⟶ₑ getE (A.cohNat t)) := by
  eff_intro' C P A Q t n x i q
  rw [Cell.val_cohNat]
  eff

@[effect] lemma cohTrans :
    Can (BASE C P A, ALL (Q : Cᵒᵖ ⥤ Cx) [TermsRep A Q] (t : P ⟶ Q),
      (INPUT i, getE (t.app (op (A.X i)))) ⟶ₑ getE (A.cohTrans t)) := by
  eff_intro' C P A Q t n x i q
  rw [Cell.val_cohTrans]
  eff

/-- To give a cochain, suffice the values at the relevant indices. -/
lemma of_diagonal :
    Can (BASE C P A,
      getE A.deg ⟶ₑ
      (INPUT i q, getE (0 : (P.obj (op (A.X i))).E q)) ⟶ₑ
      INPUT n, ALL x : (A.coh P).E n,
      (INPUT i, getE (x.val i (n - A.deg i))) ⟶ₑ
      getE x) := by
  eff_intro' C P A n x i q
  eff_cases h : q = n - A.deg i
  · eff
  · subst q
    eff
  · rw [x.supp _ _ (by omega)]
    eff

private lemma diagonal :
    Can (BASE C P A,
      getE A.deg ⟶ₑ INPUT n, getE ⇑(A.cohEEquiv P n)) := by
  eff_intro' C P A n x i
  rw [Cell.cohEEquiv_apply]
  eff

@[effect] lemma cohEEquiv :
    Can (BASE C P A,
      getE A.deg ⟶ₑ
      (INPUT i q, getE (0 : (P.obj (op (A.X i))).E q)) ⟶ₑ
      INPUT n, getE (A.cohEEquiv P n)) := by
  eff_intro' C P A n
  eff_split
  · eff_apply diagonal <;> eff
  · eff_intro x
    dsimp only
    eff_apply of_diagonal
    · eff
    · eff
    · eff
    · eff_intro i
      rw [Cell.val_cohEEquiv_symm]
      eff

@[effect] lemma enum :
    Can (BASE C P A,
      finData A.ι ⟶ₑ getE A.deg ⟶ₑ
      (INPUT i q, getE (0 : (P.obj (op (A.X i))).E q)) ⟶ₑ
      INPUT n,
      (INPUT i, enumerate ((P.obj (op (A.X i))).E (n - A.deg i))) ⟶ₑ
      enumerate ((A.coh P).E n)) := by
  eff_intro' C P A n +_
  eff_apply can_enum_surj _ _ (A.cohEEquiv P n).symm (A.cohEEquiv P n).symm.surjective
  all_goals eff

@[effect] lemma semiEq :
    Can (BASE C P A,
      finData A.ι ⟶ₑ getE A.deg ⟶ₑ INPUT n,
      (INPUT i, semiEqE ((P.obj (op (A.X i))).E (n - A.deg i))) ⟶ₑ
      semiEqE ((A.coh P).E n)) := by
  eff_intro' C P A n x y
  rw [← (A.cohEEquiv P n).injective.eq_iff]
  eff [diagonal]

@[effect] lemma decEq :
    Can (BASE C P A,
      finData A.ι ⟶ₑ getE A.deg ⟶ₑ INPUT n,
      (INPUT i, decEqE ((P.obj (op (A.X i))).E (n - A.deg i))) ⟶ₑ
      decEqE ((A.coh P).E n)) := by
  eff_intro' C P A n x y
  rw [← (A.cohEEquiv P n).injective.eq_iff]
  eff [diagonal]

@[effect] lemma eShift :
    Can (BASE C P A, ALL (s i j : ℤ) (h : s+j=i), getE (A.eShift P h)) := by
  eff_intro' C P A s i j h
  eff_split <;> eff_intro (x,h) <;> eff_apply h

open CxEff in
@[effect] lemma isoHEquiv :
    Can (RCX X Y, INPUT (e : X ≅ Y) (i : ℤ), getE e.inv ⟶ₑ getE (Cx.isoHEquiv e i)) := by
  eff_intro' X Y e i +_
  eff_change getE (e.hom.H i) ∧ₑ getE (e.inv.H i)
  eff

@[effect] lemma cohShiftIso :
    Can (BASE C P A, ALL s,
      getE (A.cohShiftIso P s) ∧ₑ getE (A.cohShiftIso P s).inv) := by
  eff_intro' C P A s
  eff_split <;> eff_intro i (x,h) <;> eff_apply h

@[effect] lemma HShift :
    Can (BASE C P A, INPUT s i j : ℤ, ALL h : s+j=i, getE (A.HShift P h)) := by
  unfold Cell.HShift
  eff

@[effect] lemma HShiftLinear :
    Can (BASE C P A, ALL (R : Type*) [Ring R] [Cx.ScalarF R P],
      INPUT s i j : ℤ, ALL h : s+j=i, getE (A.HShiftLinear P R h)) := by
  eff_intro' C P A R s i j h
  eff_change getE (A.HShift P h)
  eff

@[effect] lemma cohAlong :
    Can (BASE C P A,
      ALL (D : Type*) [Category* D] (F : C ⥤ D) (Q : Dᵒᵖ ⥤ Cx)
          [TermsRep (A.map F) Q] (t : Cx.NatX P (F.op ⋙ Q)),
      (INPUT i, getE (show _ ⟶ₖ Q.obj (op ((A.map F).X i)) from t.app (op (A.X i)))) ⟶ₑ
      getE (A.cohAlong F t)) := by
  eff_intro' C P A D F Q t n x i q
  let g : _ ⟶ₖ Q.obj (op ((A.map F).X i)) := t.app (op (A.X i))
  eff_change getE (g.f q (x.val i q))
  eff

private lemma singleIndex : Can (getE (() : Unit)) :=
  ⟨Part.none, trivial⟩

@[effect] lemma single :
    Can (ALL (C : Type*) [Category* C] (P : Cᵒᵖ ⥤ Cx) (X : C)
        [∀ q, ERep ((P.obj (op X)).E q)],
      getE (cohSingleIso P X) ∧ₑ
      ((INPUT q, getE (0 : (P.obj (op X)).E q)) ⟶ₑ getE (cohSingleIso P X).inv)) := by
  eff_intro' C P X
  eff_split
  · eff_intro n (x,hx)
    rw [Cell.cohSingleIso_hom_apply]
    eff_apply hx (() : (Cell.single X).ι) n
    · eff_apply singleIndex
    · eff
  · eff_intro _ n x i q
    eff_cases h : q = n
    · eff
    · subst q
      rw [Cell.cohSingleIso_inv_apply]
      eff
    · rw [Cochain.supp _ _ _ (by simpa using h)]
      eff


open Cx

/-- Cone/ fiber comparison. Terms represented on the cone-cell terms;
on the other cells we use the corresponding representations by restriction. -/
@[effect] lemma coneIso :
    Can (ALL (C : Type*) [Category* C] (P : Cᵒᵖ ⥤ Cx)
          (A B : Cell C) [ERep A.ι] [ERep B.ι] (f : A ⟶ B) [r : TermsRep (cone f) P],
      letI : TermsRep A P := fun i q ↦ r (.inl i) q
      letI : TermsRep B P := fun j q ↦ r (.inr j) q
      getE (cohConeIso P f) ∧ₑ getE (cohConeIso P f).inv) := by
  eff_intro C _ P A B _ _ f r
  let : TermsRep A P := fun i q ↦ r (.inl i) q
  let : TermsRep B P := fun j q ↦ r (.inr j) q
  eff_split
  · eff_intro n x
    rw [← fiber.mk_eta ((cohConeIso P f).hom.f n x)]
    eff_apply CxEff.Fiber.mk
    · eff_intro j q
      eff_change getE (x.val (.inr j) q)
      eff
    · eff_intro i q
      eff_change getE (x.val (.inl i) q)
      eff
  · eff_intro n y i q
    change A.ι ⊕ B.ι at i
    eff_destruct! i with [a] [b]
    · eff_change getE ((fiber.snd y).val a q)
      eff
    · eff_change getE ((fiber.fst y).val b q)
      eff

open CxEff in
@[effect] lemma fiber_mapIso :
    Can (RCX X Y X' Y', ALL (f : X ⟶ Y) (g : X' ⟶ Y'),
      ALL (a : X ≅ X') (b : Y ≅ Y') (w : Cx.Hom.comp g a.hom = b.hom.comp f),
      (getE a ⟶ₑ getE b ⟶ₑ getE (fiber.mapIso a b w)) ∧ₑ
      (getE a.inv ⟶ₑ getE b.inv ⟶ₑ getE (fiber.mapIso a b w).inv)) := by
  unfold fiber.mapIso
  eff

@[effect] lemma pairIso :
    Can (ALL (C : Type*) [Category* C] (P : Cᵒᵖ ⥤ Cx)
          (X Y : C) (f : Y ⟶ X) [r : TermsRep (pair f) P],
      letI : ∀ q, ERep ((P.obj (op X)).E q) := r (.inr ())
      letI : ∀ q, ERep ((P.obj (op Y)).E q) := r (.inl ())
      getE (cohPairIso P f) ∧ₑ
      ((INPUT q, getE (0 : (P.obj (op X)).E q)) ⟶ₑ
       (INPUT q, getE (0 : (P.obj (op Y)).E q)) ⟶ₑ
       getE (cohPairIso P f).inv)) := by
  eff_intro C _ P X Y f r
  let : ∀ q, ERep ((P.obj (op X)).E q) := r (.inr ())
  let : ∀ q, ERep ((P.obj (op Y)).E q) := r (.inl ())
  unfold cohPairIso
  rw [Iso.trans_inv]
  eff

end OAI.NumberTheory.Transcendence.Effective.CochainEff
