module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Wiring.Separating
public import OAI.NumberTheory.Langlands.Ctx.Context
public import OAI.NumberTheory.Langlands.Ctx.ShapeSplit
import OAI.NumberTheory.Langlands.ShapeBatch
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Positional support calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac

open Ctx Emb

private lemma splitRange {α : Type*} {x : Ctx α} (s : Set x.pos) :
    ∃ (u v : Ctx α) (e : Iso (u.pair v) x),
      s ⊆ Set.range ((inl u v).trans e.emb) ∧ sᶜ ⊆ Set.range ((inr u v).trans e.emb) := by
  classical
  let sh := Shape.chain (Fintype.card s)
  let e : sh.pos ≃ s := Fintype.equivOfCardEq (Shape.card_pos_chain _)
  let u : Ctx α := ⟨sh, fun i ↦ x.lab (e i)⟩
  let f : Emb u x :=
    ⟨fun i ↦ e i, Subtype.val_injective.comp e.injective, fun _ ↦ rfl⟩
  let p := f.split
  refine ⟨u, _, p.iso, fun i hi ↦ ⟨e.symm ⟨i,hi⟩, ?_⟩, ?_⟩
  · rw [trans_apply, Iso.emb_apply, inl_apply, p.spec]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  · intro i hi
    obtain ⟨j|j, rfl⟩ := p.iso.equiv.surjective i
    · change p.iso (.inl j) ∉ s at hi
      rw [p.spec] at hi
      exact (hi (e j).property).elim
    · exact ⟨j, rfl⟩

variable {R : Arith} {u v x y : Ctx R.Bundle}

scoped notation:max "cyl[" e "]" => Ctx.Emb.insertA e (fun A => A)

private lemma rect (X : u.space.Cut) (Y : v.space.Cut) :
    cyl[inl u v] X ⊓ cyl[inr u v] Y = X.tensor Y := by
  rw [insertA_inl, insertA_inr, Sb.tensor_eq_inf]

def Lives (s : Set x.pos) (X : x.space.Cut) : Prop :=
  ∀ {u} (e : Emb u x), s ⊆ Set.range e → ∃ Y, cyl[e] Y = X

lemma lives_cyl {s : Set x.pos} (e : Emb u x) (h : ∀ i, e i ∈ s) (X : u.space.Cut) :
    Lives s (cyl[e] X) := by
  intro v f h'
  refine ⟨cyl[e.factor f (fun i ↦ h' (h i))] X, ?_⟩
  erw [← insertA_trans, factor_trans]

lemma lives_sep {s : Set x.pos} {X Y Z : x.space.Cut} (hx : Lives s X) (hy : Lives s Y)
    (hz : Lives sᶜ Z) : (X ⊔ Y) ⊓ Z ≤ X ⊔ Y ⊓ Z := by
  obtain ⟨u, v, e, l, r⟩ := splitRange s
  obtain ⟨X', rfl⟩ := hx _ l
  obtain ⟨Y', rfl⟩ := hy _ l
  obtain ⟨Z', rfl⟩ := hz _ r
  simp only [insertA_trans]
  simp only [← insertA_sup, ← insertA_inf]
  apply insertA_mono
  rw [rect, Sb.sup_tensor, ← rect, ← rect]
  exact sup_le_sup_right inf_le_left _

/-- Support calculus indexed by sets of positions or sets of labels
(when disjoint labels use disjoint sets of positions). -/
def wiring {ι : Type*} (f : Set ι → Set x.pos)
    (m : Monotone f) (d : ∀ s, f sᶜ ⊆ (f s)ᶜ) : Wiring x.space.Cut ι where
  on_ s := Lives (f s)
  mono h l _ e g := h e ((m l).trans g)
  inf h h' _ e g := by
    obtain ⟨a,rfl⟩ := h e g
    obtain ⟨b,rfl⟩ := h' e g
    exact ⟨_, insertA_inf _ e a b⟩
  sup h h' _ e g := by
    obtain ⟨a,rfl⟩ := h e g
    obtain ⟨b,rfl⟩ := h' e g
    exact ⟨_, insertA_sup _ e a b⟩
  bot e _ := ⟨_, insertA_bot _ e⟩
  top e _ := ⟨_, insertA_top _ e⟩
  sep hx hy hz := lives_sep hx hy fun e h ↦ hz e ((d _).trans h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
