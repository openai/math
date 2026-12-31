module

public import OAI.NumberTheory.Langlands.LatticeModifications.Written
public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire

/-!
# Paying for step-only twines
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


open Fire Cube Mirror
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {T : Tray}
variable {b : Book N Badge} {R : Graded N (Token → ℤ)}
variable {ρ : N → ℝ} {n : ℕ}

/-- Twisted plain step sparks, fixed total width. -/
def StepsOf (R : Graded N (Token → ℤ)) (ρ : N → ℝ) (w : Col → ℚ) (m : ℕ) :=
  R.book.Twisted (fun A x => Tokens.Steps A ∧ Open ρ x ∧ m • Tokens.width A = w)

/-- Cash-wind on years, before paying tokens. -/
def CashWind (R : Graded N (Token → ℤ)) (ρ : N → ℝ) (m : ℕ)
    (Y : Fin n → Tokens) (p : Mixer fun j => R.book.v (Y j)) :=
  ∃ x, p.Runs ρ x ∧ ∀ j, StepsOf R ρ (Y j).width m m (Y j) (x j)

variable {w : Col → ℚ} {m k : ℕ} {A : Tokens} {x : Spigot (R.book.v A)}

lemma StepsOf.steps (h : StepsOf R ρ w m k A x) : A.Steps := by
  induction h with
  | atom h => exact h.1
  | pair e _ _ a b => rw [← e.eq]; exact fun _ z => (Finset.mem_union.mp z).elim (a _) (b _)

lemma StepsOf.le (h : StepsOf R ρ w m k A x) (p : w ≠ 0) : k ≤ A.card := by
  induction h with
  | @atom A _ h =>
    by_cases z : A = ∅
    · exact False.elim (p (h.2.2.symm.trans (by rw [z,Tokens.width_empty,smul_zero])))
    · exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr z)
  | pair e _ _ a b =>
    rw [←e.eq,Finset.card_union_of_disjoint e.disj]
    exact Nat.add_le_add a b

private def re {X X' : N} (e : X = X') (x : Spigot X) : Spigot X' := e ▸ x

private lemma re_open {X X' : N} (e : X = X') {x : Spigot X} (h : Open ρ x) :
    Open ρ (re e x) := by cases e; exact h

private lemma re_twine {X Y Z X' Y' Z' : N}
    (a : X = X') (b : Y = Y') (c : Z = Z')
    {f : Mor (X ⊗ₒ Y) Z} {g : Mor (X' ⊗ₒ Y') Z'} (h : ArrowEq f g)
    (x : Spigot X) (y : Spigot Y) :
    re c (Spigot.twine f x y) = Spigot.twine g (re a x) (re b y) := by
  cases a; cases b; cases c; cases h; rfl

private lemma re_pay (a : Written T b R) (h : StepsOf R ρ w m k A x)
    (u : A ⊆ T.kit.tokens) (e : R.book.v A = b.v A.pay) :
    b.Twisted (fun B z => Open ρ z ∧ m • Badges.width B = w) k A.pay (re e x) := by
  induction h with
  | atom h => exact .atom ⟨re_open _ h.2.1, by rw [h.1.pay_width,h.2.2]⟩
  | @pair A B C _ _ _ _ g x y l r =>
    have h := g.left.trans u
    have k := g.right.trans u
    have s := (StepsOf.steps x).plain
    have t := (StepsOf.steps y).plain
    have p : Tokens.Plain C := by rw [←g.eq]; exact s.union t
    erw [re_twine (a.page h s) (a.page k t) e (a.book_mul g u p)]
    exact .pair g.pay (l h _) (r k _)

private def rep {Y Y' : Fin n → N} (e : Y = Y') (p : Mixer Y) : Mixer Y' := e ▸ p

private lemma rep_runs {Y Y' : Fin n → N} (e : Y = Y')
    {p : Mixer Y} {x} (h : p.Runs ρ x) :
    (rep e p).Runs ρ (fun j => re (congrFun e j) (x j)) := by cases e; exact h

private def fastener {Y : Fin n → N} (p : Mixer Y) (A : Vtx n → N)
    (f : ∀ s t (e : Edge s t), Mor (A s ⊗ₒ Y e.step.choose) (A t))
    (s t : Vtx n) (e : Edge s t) :=
  Palet.plug (p.send e.step.choose) (f s t e)

private lemma bolt_congr (c : Cost N)
    {Y Y' : Fin n → N} (y : Y = Y')
    {A A' : Vtx n → N} (a : A = A')
    (p : Mixer Y)
    (f : ∀ s t (e : Edge s t), Mor (A s ⊗ₒ Y e.step.choose) (A t))
    (f' : ∀ s t (e : Edge s t), Mor (A' s ⊗ₒ Y' e.step.choose) (A' t))
    (h : ∀ s t e, ArrowEq (f s t e) (f' s t e)) :
    balance c _ (fastener p A f) = balance c _ (fastener (rep y p) A' f') := by
  cases y; cases a
  have : f = f' := by funext s t e; exact (h s t e).eq
  cases this
  rfl


theorem Written.bill_twines {Y : Fin n → Tokens} {p : Mixer fun j => R.book.v (Y j)}
    (h : Written T b R) (c : Cost N) (z : CashWind R ρ m Y p)
    (u : ∀ j, Y j ⊆ T.kit.tokens) (A : Vtx n → Tokens)
    (sub : ∀ s, A s ⊆ T.kit.tokens) (plain : ∀ s, (A s).Plain)
    (step : ∀ s t j, Step s t j → CatWords (A s) (Y j) (A t)) :
    ∃ q, Wind b ρ m (fun j => (Y j).pay) q ∧
      presses c R.book A p = presses c b (fun s => (A s).pay) q := by
  obtain ⟨x,r,v⟩ := z
  have e : (fun j => R.book.v (Y j)) = (fun j => b.v (Y j).pay) :=
    funext fun j => h.page (u j) (v j).steps.plain
  refine ⟨_,⟨_,rep_runs e r,fun j => ?_⟩,?_⟩
  · rw [(v j).steps.pay_width]
    exact re_pay h (v j) (u j) _
  · exact bolt_congr c e (show (fun s => R.book.v (A s)) = (fun s => b.v (A s).pay) from
      funext fun s => h.page (sub s) (plain s)) p (fun s t _ => R.book.mul ..)
      (fun s t _ => b.mul ..) fun s t k => h.book_mul (step _ _ _ k.step.choose_spec)
        (sub _) (plain _)

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
