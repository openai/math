module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Words
public import OAI.NumberTheory.Transcendence.Eff.Arithmetic

/-! # Effective syntax for forms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.DWords

@[effect] lemma can_deg :
    Can (ALL (A : Type*) [ERep A], INPUT (l : DWords A) (n : ℤ), getE (l.Deg n)) := by
  unfold Deg
  eff

@[effect] lemma can_base :
    Can (ALL (A : Type*) [ERep A], INPUT a : A, getE (base a)) := by
  unfold base
  eff

@[effect] lemma can_diff :
    Can (ALL (A : Type*) [ERep A] [One A], getE (1 : A) ⟶ₑ
      INPUT l : DWords A, getE l.diff) := by
  unfold diff
  eff

@[effect] lemma can_wedge :
    Can (ALL (A : Type*) [ERep A] [Mul A],
      (INPUT a b : A, getE (a*b)) ⟶ₑ
      INPUT l m : DWords A, getE (l.wedge m)) := by
  unfold wedge
  eff

@[effect] lemma can_subst :
    Can (ALL (A B : Type*) [ERep A] [ERep B],
      INPUT (l : DWords A) (f : A → B), getE (l.subst f)) := by
  unfold subst
  eff

@[effect] lemma can_eval :
    Can (ALL (A B : Type*) [ERep A] [ERep B] [Ring B],
      semiringOps B ⟶ₑ
      INPUT (f d : A → B) (l : DWords A), getE (eval f d l)) := by
  unfold eval
  eff

end OAI.NumberTheory.Transcendence.Effective.DWords
