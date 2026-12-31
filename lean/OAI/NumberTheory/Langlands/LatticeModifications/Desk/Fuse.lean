module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

/-! # A common support -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Desk
open Collapse

def Fuses (P : Desk) (d e c : P.E) : Prop :=
  ∃ a b, d = c + a ∧ e = c + b ∧ P.apart a b

variable {P Q : Desk} {d e c : P.E} {r : List P.E}

lemma Fuses.map (h : P.Fuses d e c) (f : P.Hom Q) :
    Q.Fuses (f.depth d) (f.depth e) (f.depth c) := by
  obtain ⟨a,b,rfl,rfl,g⟩ := h
  exact ⟨_,_,map_add ..,map_add ..,f.apart g⟩

lemma Fuses.zeroOn {x} (h : P.Fuses d e c) (hx : P.ZeroOn (c :: r) x) :
    P.ZeroOn (d :: e :: r) x := by
  obtain ⟨a,b,rfl,rfl,g⟩ := h
  refine .cover ⟨_, by simp,.refl (c+a)⟩ (hx.larger (by simp; intro _ i; simp [i]))
    (.cover ⟨_,by simp,.refl (c+b)⟩ (hx.larger (by simp; intro _ i; simp [i])) ?_)
  exact (ZeroOn.apart g x).larger (by simp)

lemma Budget.larger {s j k pay free dep u} (h : P.Budget s j k pay r free dep) (i : r ⊆ u) :
    P.Budget s j k pay u free dep :=
  h.mono (fun _ a => ⟨_,i a,.refl _⟩)

lemma Fuses.budget {s j k pay free dep} (h : P.Fuses d e c) (hk : 0 ≤ k)
    (hx : P.Budget s j k pay (c :: r) free dep) :
    P.Budget s j k pay (d :: e :: r) free dep := by
  obtain ⟨a,b,rfl,rfl,g⟩ := h
  refine .cover ⟨_, by simp,.refl (c+a)⟩ (hx.larger (by simp; intro _ i; simp [i]))
    (.cover ⟨_,by simp,.refl (c+b)⟩ (hx.larger (by simp; intro _ i; simp [i])) ?_)
  exact .leaf (.mono .zero hk) (fun _ _ _ => (ZeroOn.apart g _).larger (by simp))

end OAI.NumberTheory.Langlands.LatticeModifications.Desk
