module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Coat
public import OAI.NumberTheory.Langlands.LatticeModifications.WriteFlat

/-!
# Literal plain multiplication
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

open WriteFlat

variable {N : Ac.{0}} [Tensor N] {w : Weave N Badge}

lemma cell_plain (S : Scheme) (d : Draft) (p : A.Plain) :
    S.cell d A = ⟨S.base d A,∅⟩ := by
  rw [cell,dust_empty_iff.mpr p]

lemma Legible.writes (h : S.Legible d T) (v : w.Valid T.badges) (f : w.Flat T.badges) :
    S.Writes d T w.b (S.book d w) := by
  have z {A B C : Tokens} (k : CatWords A B C) (s : C ⊆ T.kit.tokens) (p : C.Plain) :
      ArrowEq ((S.book d w).mul A B C) (w.b.mul (S.base d A) (S.base d B) (S.base d C)) := by
    change ArrowEq (w.mult ..) _
    rw [cell_plain _ _ p,cell_plain _ _ (p.mono k.left),cell_plain _ _ (p.mono k.right)]
    exact mult v f (S.base_cat d k) (h.base s)
  refine ⟨?_,?_,z⟩
  · intro A a p
    change w.v _ = _
    rw [cell_plain _ _ p]
    exact (f _ (h.base a) (Bits.top ∅)).src
  · have q : CatWords (∅ : Tokens) ∅ ∅ := by constructor <;> simp
    have e := z q (empty_subset _) (by simp [Tokens.Plain])
    rw [base_empty] at e
    exact unit_unique' e ((h.valid v).lunit (empty_subset _)) (v.book.runit (empty_subset _))

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
