module

public import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ATBasic
public import OAI.NumberTheory.Langlands.OfCategory
public import OAI.NumberTheory.Langlands.TermSubst

/-!
# Pages: PP readings and forward maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open scoped Ac

variable {D C : Ac.{0}}

/-- Readings of variables over a functor into an abelian category. -/
structure Page (V : D → Type) (C : Ac.{0}) [Abel C] where
  base : AF D C
  atVar : ∀ {a}, V a → Sb (base a)

namespace Page

variable {V : D → Type} [Abel C]
variable (A B : Page V C)

def term {a} (x : PPTerm V a) : Sb (A.base a) :=
  x.eval (S := A.base.pp.toRawPP) A.atVar

section
variable {W : D → Type}

def rename (ρ : ∀ {a}, W a → V a) : Page W C :=
  ⟨A.base, fun x => A.atVar (ρ x)⟩

theorem rename_term (ρ : ∀ {a}, W a → V a) {a} (x : PPTerm W a) :
    (A.rename ρ).term x = A.term (x.rename ρ) :=
  (x.eval_rename (S := A.base.pp.toRawPP) ρ A.atVar).symm

end

def Sends (f : AT A.base B.base) : Prop :=
  ∀ ⦃a⦄ (x : V a), (f.app a).push (A.atVar x) ≤ B.atVar x

variable {A B} {f : AT A.base B.base}

theorem Sends.term (h : A.Sends B f) {a} (x : PPTerm V a) :
    (f.app a).push (A.term x) ≤ B.term x := by
  induction x with
  | var x => exact h x
  | top => exact le_top
  | bot =>
    change (f.app _).push ⊥ ≤ ⊥
    rw [Mor.push_bot]
  | sup x y hx hy =>
    change (f.app _).push (A.term x ⊔ A.term y) ≤ _
    rw [Mor.push_sup]
    exact sup_le_sup hx hy
  | inf x y hx hy =>
    change (f.app _).push (A.term x ⊓ A.term y) ≤ B.term x ⊓ B.term y
    exact le_inf (le_trans (Mor.push_mono _ inf_le_left) hx)
      (le_trans (Mor.push_mono _ inf_le_right) hy)
  | map g x hx =>
    change (f.app _).push ((A.base.map g).push (A.term x)) ≤ _
    rw [← Mor.seq_push, f.natural, Mor.seq_push]
    exact Mor.push_mono _ hx
  | pre g x hx =>
    change (f.app _).push ((A.base.map g).pull (A.term x)) ≤
      (B.base.map g).pull (B.term x)
    rw [Mor.push_le_iff, ← Mor.seq_pull, ← f.natural, Mor.seq_pull]
    apply Mor.pull_mono
    exact Mor.push_le_iff.mp hx

/-- For an isomorphism, push exact on generators implies push exact on terms. -/
theorem term_push (A B : Page V C) (f : AT A.base B.base)
    (hf : ∀ a, (f.app a).IsIso)
    (h : ∀ {a} (x : V a), (f.app a).push (A.atVar x) = B.atVar x)
    {a} (x : PPTerm V a) :
    (f.app a).push (A.term x) = B.term x := by
  apply le_antisymm
  · exact Sends.term (show A.Sends B f from fun _ v => (h v).le) x
  let e := f.iso hf
  let g : AT B.base A.base := ⟨fun a => (e.app a).inv,e.inv_natural⟩
  have cancel a : f.app a ≫ₐ g.app a = aid _ := (e.app a).hom_inv
  have hg : B.Sends A g := by
    intro a v
    rw [← h v, ← Mor.seq_push, cancel, Mor.aid_push]
  apply ((e.app a).inv_monic.push_le_push).mp
  change (g.app a).push (B.term x) ≤ (g.app a).push _
  rw [← Mor.seq_push, cancel, Mor.aid_push]
  exact hg.term x

end Page

end OAI.NumberTheory.Langlands.GaloisReciprocity
