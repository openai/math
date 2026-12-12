module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.RepeatedOperations
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Rearrangement
import OAI.NumberTheory.Transcendence.Groups.RSys.BlockMap

/-!
# Weaving blocks

Uses the Repaint helper; references there and in other TensorArrays modules.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Blend

open Tablet Matrix

variable {I : Type} [Fintype I] {X Y : I → Type} (p : ∀ i, Tablet (X i)) (q : ∀ i, Tablet (Y i))

private abbrev c := ((sigma p).sum (sigma q)).clay
private abbrev d := (sigma (fun i => (p i).sum (q i))).clay

private def cross : (c p q).Var ≃ (d p q).Var where
  toFun
    | ⟨⟨false,i,j⟩,x⟩ => ⟨⟨i,false,j⟩,x⟩
    | ⟨⟨true,i,j⟩,x⟩ => ⟨⟨i,true,j⟩,x⟩
  invFun
    | ⟨⟨i,false,j⟩,x⟩ => ⟨⟨false,i,j⟩,x⟩
    | ⟨⟨i,true,j⟩,x⟩ => ⟨⟨true,i,j⟩,x⟩
  left_inv := by rintro ⟨⟨(_|_),i,j⟩,x⟩ <;> rfl
  right_inv := by rintro ⟨⟨i,(_|_),j⟩,x⟩ <;> rfl

private lemma across : (d p q).Repaint (c p q) (cross p q) := by
  rintro ⟨(_|_),i,j⟩
  · exact ⟨⟨i,false,j⟩,id,.refl _,fun _ => rfl⟩
  · exact ⟨⟨i,true,j⟩,id,.refl _,fun _ => rfl⟩

private lemma back : (c p q).Repaint (d p q) (cross p q).symm := by
  rintro ⟨i,(_|_),j⟩
  · exact ⟨⟨false,i,j⟩,id,.refl _,fun _ => rfl⟩
  · exact ⟨⟨true,i,j⟩,id,.refl _,fun _ => rfl⟩

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [DecidableEq I] [∀ i, DecidableEq (Y i)]
  (A : ∀ i, Matrix (Y i) (X i) ℂ)

private lemma joins : ((sigma p).merge (sigma q) (blockDiagonal' A)).Repaint
    (sigma (fun i => (p i).merge (q i) (A i))) := by
  refine ⟨cross p q, across p q, back p q, fun v y => ?_⟩
  simp only [sol_merge, sol_sigma]
  constructor
  · intro h
    choose a b l r e using h
    refine ⟨Sigma.uncurry a,Sigma.uncurry b,l,r,?_⟩
    ext ⟨i,j⟩
    rw [Pi.add_apply, Groups.blockDiagonal'_mulVec]
    exact congrFun (e i) _

  · rintro ⟨a,b,l,r,rfl⟩ i
    refine ⟨_,_,l i,r i,?_⟩
    ext
    simp only [Pi.add_apply, Function.comp_apply, Groups.blockDiagonal'_mulVec]

variable [∀ i, DecidableEq (X i)]

private lemma meets : ((sigma p).guardAlong (sigma q) (blockDiagonal' A)).Repaint
    (sigma (fun i => (p i).guardAlong (q i) (A i))) := by
  refine ⟨cross p q, across p q, back p q, fun v x => ?_⟩
  have e (i : I) : (blockDiagonal' A *ᵥ x) ∘ Sigma.mk i = A i *ᵥ (x ∘ Sigma.mk i) :=
    funext fun _ => Groups.blockDiagonal'_mulVec ..
  simp only [sol_guardAlong, sol_sigma, forall_and, e]
  rfl

private lemma swap {Z : Type} [Fintype Z] [DecidableEq Z] {p q : Tablet Z}
    (h : p.Repaint q) (f : ValuationType) {L} (hl : 1 ≤ L) : Swap p q f L :=
  ⟨h.literal f hl, h.symm.literal f hl⟩

private lemma weaves (f : ValuationType) {L} (hl : 1 ≤ L) : Weaves X p Y q f L :=
  ⟨fun A => swap (joins p q A) f hl, fun A => swap (meets p q A) f hl⟩

public theorem Laws.of_prerequisites : Laws where
  recipe _ _ _ _ _ _ _ p A _ := Blend.recipe p A
  operator _ _ _ _ A _ := Blend.operator A
  inverse _ _ _ _ _ _ _ _ p A B _ := Blend.inverse p A B
  parts _ _ T _ p _ := Blend.parts T p
  weaves _ _ _ _ _ _ _ _ _ p q := Blend.weaves p q
  duplications _ := Blend.duplications

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Blend
