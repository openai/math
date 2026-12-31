module

public import OAI.NumberTheory.Langlands.PPTerm.Term
public import OAI.NumberTheory.Langlands.RawPP.PPOps

@[expose] public section

namespace OAI.NumberTheory.Langlands

universe u v

variable {C : Ac.{u}}

/-- Tree of variable occurrences. Under evaluation, the direct sum of the predicates
assigned to these occurrences lives on the corresponding direct sum of wires. -/
inductive PPOccs (V : C → Type v) : Type (max u v)
  | empty
  | var {X} (x : V X)
  | pair (a b : PPOccs V)

variable {V : C → Type v} {S : RawPP C}

namespace PPOccs

@[instance_reducible] def wire : PPOccs V → C
  | .empty => 0
  | @PPOccs.var _ _ X _ => X
  | .pair a b => bip a.wire b.wire

def eval (e : ∀ {X}, V X → S.pred X) : (o : PPOccs V) → S.pred o.wire
  | .empty => (⊤ : S.pred 0)
  | .var x => e x
  | .pair a b => S.prod (a.eval e) (b.eval e)

def term : (o : PPOccs V) → PPTerm V o.wire
  | .empty => .top
  | .var x => .var x
  | .pair a b =>
    (show PPTerm V (bip _ _) from .inf (.pre bip.fst a.term) (.pre bip.snd b.term))

theorem eval_term (e : ∀ {X}, V X → S.pred X) (o : PPOccs V) :
    o.term.eval e = o.eval e := by
  induction o with
  | empty => rw [term, eval]; rfl
  | var x => rw [term, eval]; rfl
  | pair a b ha hb =>
    rw [term, eval, ← ha, ← hb]
    rfl

end PPOccs

/-- The variable occurrences of a term. -/
def PPTerm.occs {X} : PPTerm V X → PPOccs V
  | .var x => .var x
  | .top => .empty
  | .bot => .empty
  | .sup s t => .pair s.occs t.occs
  | .inf s t => .pair s.occs t.occs
  | .map _ t => t.occs
  | .pre _ t => t.occs

end OAI.NumberTheory.Langlands
