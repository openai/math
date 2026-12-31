module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pack.Route
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Session.Twin

/-!
# Word of sessions
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F : N} {ι κ τ : Type}
variable {X Y Z G : N} {g : Gallery D} {s : Session g ι} {t : Session g κ}

variable {α : Type} (w : Ctx α)

@[instance_reducible]
def Session.word (s : α → Session g Unit) : Session g w.pos :=
  Shape.rec
    (motive := fun w => (w.pos → α) → Session g w.pos)
    (fun _ => .one g Empty)
    (fun x => s (x ()))
    (fun _ _ l r x => (l (x ∘ Sum.inl)).pair (r (x ∘ Sum.inr)))
    w.shape w.lab

variable {S : α → Session g Unit}

@[instance_reducible]
def Session.Twin.word (T : ∀ x, (S x).Twin) : (Session.word w S).Twin :=
  Shape.rec
    (motive := fun w => (x : w.pos → α) → (Session.word ⟨w,x⟩ S).Twin)
    (fun _ => .empty _)
    (fun x => T (x ()))
    (fun _ _ l r x => (l (x ∘ Sum.inl)).pair (r (x ∘ Sum.inr)))
    w.shape w.lab

lemma Session.Twin.open_word (T : ∀ x, (S x).Twin) (i : w.pos) (d : g.Addr)
    (h : ((),d) ∈ (T (w.lab i)).openAir) :
    (i,d) ∈ (word w T).openAir := by
  induction w using Ctx.induction with
  | one => exact Empty.elim i
  | leaf => exact h
  | pair w w' l r =>
    cases i with
    | inl i => exact open_pair_inl (word w T) (word w' T) (l i h)
    | inr i => exact open_pair_inr (word w T) (word w' T) (r i h)

namespace Pack
variable {A L : α → N}

@[instance_reducible]
def word (P : ∀ x, Pack (S x) (A x) (L x)) :
    Pack (Session.word w S) (w.eval A) (w.eval L) :=
  Shape.rec
    (motive := fun w => (x : w.pos → α) →
      Pack (Session.word ⟨w,x⟩ S) (w.eval (A ∘ x)) (w.eval (L ∘ x)))
    (fun _ => .one g Empty)
    (fun x => P (x ()))
    (fun _ _ l r x => (l (x ∘ Sum.inl)).pair (r (x ∘ Sum.inr)))
    w.shape w.lab

variable {w}

lemma route (P : ∀ x, Pack (S x) (A x) (L x)) {v} (i : w.Iso v) :
    (word w P).Through (word v P) i.equiv (i.coh A) (i.coh L) := by
  induction i using Ctx.Iso.induction with
  | refl =>
    rw [Ctx.Iso.coh_refl, Ctx.Iso.coh_refl]
    exact .refl _
  | trans _ _ h k =>
    rw [Ctx.Iso.coh_trans, Ctx.Iso.coh_trans]
    exact h.trans k
  | symm _ h =>
    rw [Ctx.Iso.coh_symm, Ctx.Iso.coh_symm]
    exact h.symm
  | pair _ _ h k =>
    rw [Ctx.Iso.coh_pair, Ctx.Iso.coh_pair]
    exact h.pair k
  | assoc a b c =>
    rw [Ctx.Iso.coh_assoc, Ctx.Iso.coh_assoc]
    exact Through.assoc (word a P) (word b P) (word c P)
  | braid a b =>
    rw [Ctx.Iso.coh_braid, Ctx.Iso.coh_braid]
    exact Through.braid (word a P) (word b P)
  | lunit a =>
    rw [Ctx.Iso.coh_lunit, Ctx.Iso.coh_lunit]
    exact Through.lunit (word a P)
  | runit a =>
    rw [Ctx.Iso.coh_runit, Ctx.Iso.coh_runit]
    exact Through.runit (word a P)

end Pack
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
