module

public import OAI.NumberTheory.Langlands.PPTerm.Term
public import OAI.NumberTheory.Langlands.Cospan

/-!
# Compilation of terms on cospans
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PPTerm

variable {C : Ac} {V : C → Type*} {X : C}

def toCospan (e : ∀ {X}, V X → Cospan X) {X} : PPTerm V X → Cospan X
  | .var x => e x
  | .top => Cospan.top _
  | .bot => Cospan.bot _
  | .sup s t => (toCospan e s).sup (toCospan e t)
  | .inf s t => (toCospan e s).inf (toCospan e t)
  | .map f t => (toCospan e t).map f
  | .pre f t => (toCospan e t).pre f

theorem eval_toCospan (e : ∀ {X}, V X → Cospan X) (S : PP C) (t : PPTerm V X) :
    (t.toCospan e).eval S = t.eval (fun x => (e x).eval S) := by
  induction t <;>
    simp only [toCospan, eval, Cospan.eval_top, Cospan.eval_bot, Cospan.eval_sup,
      Cospan.eval_inf, Cospan.eval_map, Cospan.eval_pre, *]

theorem exists_ppair (t : PPTerm V X) [∀ X, IsEmpty (V X)] :
    ∃ (Y Z : C) (f : Mor X Y) (g : Mor Z Y),
      ∀ (S : PP C) (e : ∀ {X}, V X → S.pred X), t.eval e = S.ppair f g := by
  let en : ∀ {X}, V X → Cospan X := fun x => isEmptyElim x
  let p := t.toCospan en
  refine ⟨p.Y,p.Z,p.f,p.g,fun S e => ?_⟩
  have h : @e = fun _ x => (en x).eval S := by
    funext Y x
    exact isEmptyElim x
  rw [h]
  exact (eval_toCospan en S t).symm

end OAI.NumberTheory.Langlands.PPTerm
