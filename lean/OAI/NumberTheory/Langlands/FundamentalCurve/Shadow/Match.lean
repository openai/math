module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stable
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Backdrop

/-!
# Matching wire labels

Two realizations use the same pool of wires. Wire objects agree
definitionally, but "live" may differ as a predicate (the same
rank computed two ways); the pool-indexing subtype thus changes.
If these predicates agree pointwise, transfer the second screen
back to the original pool. Then on both screens a word has the
same tensor shape.

This helper is used when defining operator correspondences
in Paper 3 §12.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

open scoped Ac

namespace Pool

variable {k V V' : Type} [CommRing k] {P : Pool V}

/-- Relabel a word along an equivalence. Slots don't change. -/
abbrev Word.relabel (w : P.Word) (e : V ≃ V') : (P.relabel e).Word where
  ctx := w.ctx.relabel e
  slot := w.slot
  injective := w.injective
  label i := congrArg e (w.label i)

@[simp] theorem Word.rows_relabel (w : P.Word) (e : V ≃ V') :
    (w.relabel e).rows = w.rows := rfl

/-- The second model, viewed on the original pool. -/
abbrev orig (e : V ≃ V') (d : Model k (P.relabel e)) : Model k P :=
  { d with
    move p := d.move (P.relabelMove e p)
    move_mem p := d.move_mem (P.relabelMove e p)
    move_congr := fun {_ _ p q} => d.move_congr
      (p := P.relabelMove e p) (q := P.relabelMove e q)
    move_one := d.move_one
    move_mul p q := d.move_mul (P.relabelMove e p) (P.relabelMove e q) }

@[simp] theorem orig_move (e : V ≃ V') (d : Model k (P.relabel e)) (p) :
    (orig e d).move p = d.move (P.relabelMove e p) := rfl

/-- Identification of labels (typically, live wires). -/
abbrev same {q q' : V → Prop} (h : ∀ x, q x ↔ q' x) :
    Subtype q ≃ Subtype q' :=
  Equiv.subtypeEquivRight h

theorem exists_word_eq {q q' : V → Prop} {P : Pool (Subtype q)}
    (h : ∀ x, q x ↔ q' x) (w : (P.relabel (same h)).Word) :
    ∃ v : P.Word, w = v.relabel (same h) := by
  have : q = q' := funext (fun x => propext (h x))
  subst q'
  exact ⟨w,rfl⟩

end Pool

namespace Screen

open Pool

variable {C : Ac.{0}} [Tensor C] {k : Type} [CommRing k]
variable {q q' : C → Prop} {P : Pool (Subtype q)}
    (h : ∀ x, q x ↔ q' x)
    {d : Model k (P.relabel (same h))}

def original (S : Screen Subtype.val d) :
    Screen Subtype.val (orig (same h) d) :=
  ⟨fun w => S.put (w.relabel (same h))⟩

theorem Stable.original {S : Screen Subtype.val d} (hs : S.Stable) :
    (S.original h).Stable := by
  have : q = q' := funext (fun x => propext (h x))
  subst q'
  exact hs

end Screen

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
