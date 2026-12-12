module

public import OAI.NumberTheory.Transcendence.Eff.Cochain
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Cross

/-! # Effective products on cochains -/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.Effective.CxEff.Pairings

open Cx


instance rep (X : Cx) (Y : Cx) (Z : Cx)
    [∀ i, ERep (X.E i)] [∀ i, ERep (Y.E i)] [∀ i, ERep (Z.E i)] :
    ERep (Pairing X Y Z) :=
  ⟨fun p => INPUT i j k : ℤ, ALL h : i+j=k, getE (p.f h)⟩

@[effect] lemma f :
    Can (RCX X Y Z, INPUT (p : Pairing X Y Z) (i j k : ℤ),
      ALL h : i+j=k, getE (p.f h)) := by
  eff_intro' X Y Z (p,h)
  eff_apply h

@[effect] lemma flip :
    Can (RCX X Y Z, (INPUT i, addGroupOps (Z.E i)) ⟶ₑ
      INPUT p : Pairing X Y Z, getE p.flip) := by
  eff_intro' X Y Z p i j k h y x
  rw [Pairing.flip_f_apply]
  eff

@[effect] lemma pre :
    Can (RCX X Y Z X' Y',
      INPUT (p : Pairing X Y Z) (a : X' ⟶ₖ X) (b : Y' ⟶ₖ Y),
        getE (p.pre a b)) := by
  eff_intro' X Y Z X' Y' p a b i j k h x y
  rw [Pairing.pre_f_apply]
  eff

@[effect] lemma post :
    Can (RCX X Y Z Z', INPUT (p : Pairing X Y Z) (c : Z ⟶ₖ Z'),
      getE (p.post c)) := by
  eff_intro' X Y Z Z' p c i j k h x y
  rw [Pairing.post_f_apply]
  eff

@[effect] lemma H :
    Can (RCX X Y Z, INPUT (p : Pairing X Y Z) (i j k : ℤ),
      ALL h : i+j=k, getE (p.H h)) := by
  eff_intro' X Y Z p i j k h (a,ha) (b,hb)
  eff_obtain x hx := ha
  eff_obtain y hy := hb
  rw [← hx.2, ← hy.2, Pairing.H_cl _ _ hx.1 hy.1]
  have := p.cycle h hx.1 hy.1
  eff

@[effect] lemma linear :
    Can (RCX X Y Z, ALL (R : Type*) [CommRing R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R],
      INPUT (p : Pairing X Y Z) (i j k : ℤ),
        ALL (hp : p.Bilinear R) (h : i+j=k), getE (p.fLinear hp h) ∧ₑ getE (p.HLinear hp h)) := by
  eff_intro' X Y Z R p i j k hp h
  eff_change getE (p.f h) ∧ₑ getE (p.H h)
  eff

open Cell CochainEff

@[effect] lemma cell :
    Can (ALL (C : Type*) (D : Type*) (E : Type*) [Category* C] [Category* D] [Category* E]
          (F : C × D ⥤ E) (P : Cᵒᵖ ⥤ Cx) (Q : Dᵒᵖ ⥤ Cx) (R : Eᵒᵖ ⥤ Cx)
          (A : Cell C) (B : Cell D) [ERep A.ι] [ERep B.ι] (t : Cross F P Q R)
          [TermsRep A P] [TermsRep B Q] [TermsRep (tensor F A B) R],
      getE A.deg ⟶ₑ getE B.deg ⟶ₑ
      (INPUT c q, addGroupOps ((R.obj (op ((tensor F A B).X c))).E q)) ⟶ₑ
      (INPUT a b, getE (show Pairing _ _ (R.obj (op ((tensor F A B).X (a,b)))) from
        t.app (A.X a) (B.X b))) ⟶ₑ
      getE (t.cell A B)) := by
  eff_intro' C D E F P Q R A B t i j k h x y (c,hc) r
  eff_change getE (show A.ι × B.ι from c) at hc
  rw [show c = (c.1, c.2) from rfl, Cross.val_cell]
  eff

end OAI.NumberTheory.Transcendence.Effective.CxEff.Pairings
