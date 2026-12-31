module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot

/-!
# Recovering pegs
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {F : AF N C} {A : Active F}
variable {G : Type} [AddCommGroup G] {R : Graded N G}

lemma pure_surj {g : G} (h : 0 = g) {X Y : N} (f : Car R A g X Y) :
    ∃ p : Mor (F X) (F Y), (Car.pure R A p).regrade h = f := by
  subst g
  refine ⟨f.arr ≫ₐ F.map (R.eta Y).inv, ?_⟩
  change (f.arr ≫ₐ F.map (R.eta Y).inv) ≫ₐ F.map (R.eta Y).hom = f.arr
  rw [Mor.seq_assoc, ← AF.map_seq]
  simp

variable {K : Ac.{0}} [Tensor K]

lemma Rod.purify (x : Rod K G) {c} (p : x.peg c) (w : x.entry c c) :
    ∃ q, x.pure c q = w ∧ (x.pure c p = w → p = q) := by
  by_cases h : x.pure c p = w
  · exact ⟨p,h,fun _ => rfl⟩
  obtain ⟨q,e⟩ := pure_surj (sub_self _).symm w
  exact ⟨q,e,fun a => (h a).elim⟩

lemma Lot.purify {I : Type} (x : Lot K I) {c} (p : x.Peg c)
    (w : Shoot x.M (x.grain c) (x.grain c))
    (h : ∀ᶠ i in x.U.f, (x.pure p).val i = w.val i) :
    ∃ q, x.pure q = w ∧ ∀ᶠ i in x.U.f, p i = q i := by
  choose q e g using fun i => (x.rod i).purify (c := c.atom i) (p i) (w.val i)
  exact ⟨q,funext e,h.mono g⟩

lemma hedge_arrow_ext {I : Type} {M : Machine I} {H : Hedge M} {a b}
    {f g : H.Arrow a b} (e : f.shoot = g.shoot) : f = g := by
  cases f; cases g; cases e; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
