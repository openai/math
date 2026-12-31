module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Swap

/-!
# Legacy trace of a swap
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K N : Ac.{0}} [Tensor K] [Tensor N] {G : TFun K N}
    {m : Mill K Badge} {s : Swap m} {D : Finset Badges}

namespace Swap

def here (s : Swap m) (g : Chart m G) : Swap g.mill := ⟨(s.serve g).mill.r⟩

lemma Keeps.here (h : s.Keeps D) (g : Chart m G) : (s.here g).Keeps D where
  carrier := h.carrier.map G
  turn {A} k j a := by
    have e := h.carrier.obj k
    have i {X Y Z} (e : Y = Z) : ArrowEq (G.mul X Y).inv (G.mul X Z).inv := by
      cases e; exact .rfl
    exact ((h.turn k j a).map G.toAF).seq
      ((i e).seq ((ArrowEq.refl (g.db j)).wr (congrArg _ e)))

omit [Tensor K] in
private theorem eqn {V E : Type} {p q : Problem K V E}
    (x : p.X = q.X) (y : p.Y = q.Y) (s : p.src = q.src)
    (l : ∀ e k, ArrowEq (p.leg e k) (q.leg e k)) : p = q := by
  cases p; cases q
  dsimp only at *
  cases x; cases y; cases s
  cases funext fun e => funext fun k => (l e k).eq
  rfl

lemma Keeps.cell (h : s.Keeps D) (c : Cell Badge) (k : c.G ⊆ D) :
    s.issue.cell c = m.cell c := by
  have e : s.issue.car c.G = m.car c.G := h.carrier.obj k
  have t A : s.issue.term A c.G = m.term A c.G :=
    congrArg (m.b.v A ⊗ₒ ·) e
  refine eqn (funext fun _ => t _) (funext fun _ => t _) rfl ?_
  intro a l
  have turn : ArrowEq (s.issue.turn c.G a.j l) (m.turn c.G a.j l) :=
    (h.turn k a.j a.mates.mem).seq ((ArrowEq.refl (m.proj a.j l)).wr e)
  have i {X Y Z Z' : K} (e : Z = Z') :
      ArrowEq (tAssoc X Y Z).inv (tAssoc X Y Z').inv := by cases e; exact .rfl
  exact (turn.wl rfl).seq ((i e).seq ((ArrowEq.refl _).wr e))

end Swap

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
