module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Margin
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Kit

/-!
# Stretching and paying all bright plates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

open Wall Lab

namespace Salary

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {s : Station I} {v : Viewer M} {Q : Counter S s.F}

namespace Valid

variable {a : Salary s v Q} (h : a.Valid)
include h

lemma raises {w : Qty} {b} (hs : s.F.supports w) (hw : 0 ≤ w) (hb : b ∈ Q.costs.E) :
    a.recipe.duo.Raises w b := by
  intro x d p
  refine ⟨⟨?_, add_nonneg p.1.nonneg hw, ?_⟩, h.heading.add p.2 hb⟩
  · intro c hc; rw [Pi.add_apply, p.1.supports c hc, hs c hc, add_zero]
  · intro i hi
    obtain ⟨k,hk⟩ := p.1.positive i hi
    exact ⟨k,add_pos_of_pos_of_nonneg hk (hw _)⟩

lemma due_valid {b} (hb : b ∈ Q.costs.E) (k) :
    a.orchard.Valid (a.recipe.due b k) := by
  cases k
  · exact h.fee_valid hb
  · exact (h.fee_valid hb).shift h.ready.sound h.ready.window.le

lemma squeeze (x y b) (hb : b ∈ Q.costs.E) (k) :
    Squeeze s x y (a.recipe.duo.cut b k) (a.recipe.duo.cut b k) :=
  h.squeezed _ (h.due_valid hb k) x y

lemma stretch : a.office.duo.Stretch s :=
  fun _ _ p _ hy _ => ⟨⟨hy,p.2⟩,h.squeeze _ _ _ p.2⟩

variable [Kit]

lemma backed : a.recipe.Backed Q.ledger.heading :=
  Kit.backed h.mild h.ready h.recipe

lemma pays {y b} (l : a.office.duo.zone y b) (k) :
    a.office.duo.Pays s y b (a.office.duo.cut b k) k :=
  h.backed.pays l (h.raises l.1.supports l.1.nonneg l.2) k

lemma regular :
    a.office.duo.Regular s Q.ledger.heading :=
  ⟨h.backed.rates, h.stretch, fun _ _ l => h.pays (h.heading.bright l)⟩

lemma quote {x b} (l : Q.ledger.live x b) (z : s.pad = 0) :
    a.office.duo.Quote s x b (a.q.rate * (a.q.W * a.orchard.gross (a.q.ink x))) :=
  h.backed.exact l z

end Valid

end Salary

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
