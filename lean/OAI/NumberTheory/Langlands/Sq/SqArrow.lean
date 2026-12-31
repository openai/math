module

public import OAI.NumberTheory.Langlands.Sq.SqSquare

/-! # Inducing totalized arrows -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Sq

open scoped Ac

variable {C : Ac} [Abel C] {A B X Y : C}

lemma Square.uniq {q : Sq A X} {r : Sq B Y} {a f b g}
    (h : q.Square r a f) (k : q.Square r b g) (e : a = b) : f = g := by
  subst b; exact h.unique k

/-- Induce an arrow when possible, given partial presentations. -/
@[no_expose] def arrow {p t : Prop}
    (q : p → Sq A X) (r : t → Sq B Y)
    (a : Mor A B) : Mor X Y :=
  open Classical in
  if h : ∃ f, ∀ hp ht, (q hp).Square (r ht) a f then h.choose else 0

lemma square_arrow {p t : Prop} (q : p → Sq A X) (r : t → Sq B Y) {a}
    (hp : p) (ht : t) (h : (q hp).Carries (r ht) a) :
    (q hp).Square (r ht) a (arrow q r a) := by
  have hex : ∃ f, ∀ hp ht, (q hp).Square (r ht) a f :=
    ⟨h.map, fun _ _ => h.square⟩
  rw [arrow, dite_eq_left hex]
  exact hex.choose_spec hp ht

@[no_expose] def send (q : Sq A X) (r : Sq B Y) (a : Mor A B) : Mor X Y :=
  arrow (fun _ : True => q) (fun _ : True => r) a

lemma square_send {q : Sq A X} {r : Sq B Y} {a} (h : q.Carries r a) :
    q.Square r a (q.send r a) :=
  square_arrow (fun _ : True => q) (fun _ : True => r) trivial trivial h

end OAI.NumberTheory.Langlands.Sq
