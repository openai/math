module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Rails
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomePost

/-!
# Permits over reed maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Ordnance Lab Mint WT

variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S}
  {σ τ : Type} {E : A.Edition σ} {F : A.Edition τ}
  {a b : ℕ} {q r : Eon} {h : q.Valid S a} {h' : r.Valid S b}
  {i : R.I} {α β : Type} [Finite α] [Finite β]
  {N N' : Node R.k}

variable (P : Street E (h.reed i α) N) (Q : Street F (h'.reed i β) N')
  (g : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (rel : A.D.Dye α → A.D.Dye β → Prop)
  (w : N'.Map N)
  (u : (h'.reed i β).Map (h.reed i α))

def ByTrack (x : P.cells) (y : Q.cells) (m : (P.post.q x).Map (Q.post.q y)) : Prop :=
  ∃ f : (P.val x).Arrow (Q.val y), f.Tracks u ∧ m = E.token F g f

variable [Finite σ]

structure Walkway : Prop where
  reads ⦃x y⦄ : h.Clear x → h'.Clear y → rel x y →
    u.Reads (h'.light i y) (h.light i x)
  rails : Rails P.post Q.post (.plain A g) rel w.roof (ByTrack P Q g u)
end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
