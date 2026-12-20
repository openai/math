module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Core

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open DeskTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β A B : Type}

/-- A robust linear marking predicate on desk signals. -/
structure Mark (P : Setup K S) (A : Type) [AddCommGroup A] where
  check {α : Type} : Desk P α → (α → A) → Prop
  sub {α : Type} {x : Desk P α} {f g} :
    check x f → check x g → check x (f-g)
  carry {α β : Type} {x : Desk P α} {y : Desk P β} {f g} :
    check x f → x.Carries f y g → check y g
  vanish {α : Type} {x : Desk P α} {f} : x.Vanish f → check x f
  zero {α : Type} {x : Desk P α} : check x 0

variable [AddCommGroup A] [AddCommGroup B]

namespace Mark

variable (m : Mark P A)

def accepts (p : Flow.Packet P.flow A) : Prop :=
  m.check p.desk.2 p.signal

variable {x : Desk P α} {f g : α → A}

lemma neg (h : m.check x f) : m.check x (-f) := by
  simpa using m.sub m.zero h

lemma add (h : m.check x f) (k : m.check x g) : m.check x (f+g) := by
  simpa using m.sub h (m.neg k)

lemma of_sub (h : m.check x g) (k : x.Vanish (f-g)) : m.check x f := by
  simpa using m.add (m.vanish k) h

variable {I : Type}

lemma sum (s : Finset I) (F : I → α → A) (h : ∀ i, m.check x (F i)) :
    m.check x (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (m.zero (x := x))
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact m.add (h i) ih

def pull (l : B →+ A) : Mark P B where
  check x f := m.check x (l ∘ f)
  sub hf hg := by
    convert m.sub hf hg using 1
    ext
    simp
  carry h hc := m.carry h (hc.comp _)
  vanish h := m.vanish (h.comp _)
  zero {α} {x} := by
    convert m.zero (x := x) using 1
    ext
    simp

def all (M : I → Mark P A) : Mark P A where
  check x f := ∀ i, (M i).check x f
  sub hf hg i := (M i).sub (hf i) (hg i)
  carry hf hc i := (M i).carry (hf i) hc
  vanish h i := (M i).vanish h
  zero i := (M i).zero

def both (m' : Mark P A) : Mark P A where
  check x f := m.check x f ∧ m'.check x f
  sub hf hg := ⟨m.sub hf.1 hg.1, m'.sub hf.2 hg.2⟩
  carry hf h := ⟨m.carry hf.1 h, m'.carry hf.2 h⟩
  vanish h := ⟨m.vanish h, m'.vanish h⟩
  zero := ⟨m.zero, m'.zero⟩

def Stronger (n : Mark P A) : Prop :=
  ∀ {α : Type} {x : Desk P α} {f : α → A}, m.check x f → n.check x f

def any : Mark P A where
  check _ _ := True
  sub _ _ := trivial
  carry _ _ := trivial
  vanish _ := trivial
  zero := trivial

end Mark

end OAI.NumberTheory.RankCircuits.Frost
