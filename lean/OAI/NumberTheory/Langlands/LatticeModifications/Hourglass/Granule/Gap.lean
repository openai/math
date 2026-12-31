module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule.Fill

/-!
# Priority gaps

Fill keeps the coarse priority prefix. The remaining tail of priority
is (room, encoding); a low-role request uses an odd room indexed by its
encoding. Fill has high role and its room is even, just below the original
room in the low-role case.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule

open Supply

-- “z sits just below y against competitor x.”
private def Just {α : Type} [LT α] (x y z : α) : Prop :=
  z < y ∧ (x < y → x < z)

private lemma prepend {α : Type} [LinearOrder α] {x y z : α} (i j : ℕ) (h : Just x y z) :
    Just (toLex (i, x)) (toLex (j, y)) (toLex (j, z)) := by
  rw [Just, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
  exact ⟨.inr ⟨rfl, h.1⟩, Or.imp_right (And.imp_right h.2)⟩

private lemma bottom (x y z : ℕ) :
    Just (toLex (2*x+1, x)) (toLex (2*y+1, y)) (toLex (2*y, z)) := by
  simp only [Just, Prod.Lex.toLex_lt_toLex]
  omega

open Request

private lemma tail {a : Form} (ha : a.Low) :
    a.request.priorityTail = toLex (2 * enc a.request + 1, enc a.request) := by
  simp only [Form.request, priorityTail, ite_eq_right (Nat.not_lt_of_le ha)]

private lemma tail_fill (a : Form) (q i) :
    (a.fill q i).request.priorityTail =
      toLex (2 * enc a.request, enc (a.fill q i).request) := by
  have h : (a.fill q i).token.addr.n < (a.fill q i).token.addr.role :=
    lt_of_not_ge (a.high q i)
  have e : (a.fill q i).token.addr.role - ((a.fill q i).token.addr.n + 1)
      = enc a.request := Nat.add_sub_cancel_left ..
  simp only [Form.request, priorityTail, ite_eq_left h, e]

public lemma gap : Granule.Gap := by
  intro a ha q i
  suffices h : ∀ b : Form, b.Low →
      Just b.request.priority a.request.priority (a.fill q i).request.priority from
    ⟨(h a ha).1, fun b hb => (h b hb).2⟩
  intro b hb
  iterate 5 apply prepend
  change Just b.request.priorityTail a.request.priorityTail (a.fill q i).request.priorityTail
  rw [tail hb, tail ha, tail_fill]
  exact bottom ..

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule
