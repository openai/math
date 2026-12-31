module

public import OAI.NumberTheory.Langlands.LatticeModifications.EntrySunrise
import OAI.NumberTheory.Langlands.LatticeModifications.WriteFlat

/-!
# On flat weaves, multiplication along ordinary pages is literal

Derive the comparison at the problem column using validity there;
the ordinary coord maps are unit insertions by flatness, allowing
cancellation. Recover the units by uniqueness.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply Dust
open scoped Ac
open WriteFlat

public theorem weaveWriteLaw : WeaveWriteLaw where
  written := by
    intro N _ T R w n v f g
    have cell {A : Tokens} (p : A.Plain) : T.cell A = ⟨A.pay,∅⟩ := by
      rw [Tray.cell,p.base,p.dust]
    have sl {A : Tokens} (s : A ⊆ T.kit.tokens) (p : A.Plain) : A.pay ⊆ T.badges :=
      p.base T ▸ n.base_sub s
    have ml {A B C : Tokens} (j : CatWords A B C) (s : C ⊆ T.kit.tokens) (p : C.Plain) :
        ArrowEq (R.mul j.add) (w.b.mul A.pay B.pay C.pay) := by
      have e := g.mul j s
      simp only [Graded.book,dite_eq_left j.add,Tray.weaveBook] at e
      rw [cell p,cell (p.mono j.left),cell (p.mono j.right)] at e
      exact e.trans (mult v f j.pay (sl s p))
    refine ⟨?_,?_,ml⟩
    · intro A s p
      refine (g.obj s).trans ?_
      simp only [Tray.weaveBook,cell p]
      exact (f _ (sl s p) (Bits.top _)).src
    · have self {a : Token → ℤ} (ha : a = 0) (e : a+a = a) :
          ArrowEq (R.mul (zero_add 0)) (R.mul e) := by cases ha; exact .rfl
      have j : CatWords (∅ : Tokens) ∅ ∅ := by constructor <;> simp
      have e := (self deg_empty _).trans (ml j (Finset.empty_subset _) (by simp [Tokens.Plain]))
      rw [Tokens.pay_empty] at e
      exact unit_unique' e (R.lunit 0) (v.book.runit (Finset.empty_subset _))

end OAI.NumberTheory.Langlands.LatticeModifications
