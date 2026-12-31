module

public import OAI.NumberTheory.Langlands.Probe.Stack
public import OAI.NumberTheory.Langlands.Probe.Reframe

/-!
# Swap two pricing directions
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory DG

variable {ι κ : Type}

lemma upper_pair {z : ι → ℂ} {w : κ → ℂ}
    (hz : z ∈ upper) (hw : w ∈ upper) :
    Sum.elim z w ∈ upper := by
  rintro (i | i)
  · exact hz i
  · exact hw i

/-- Exchanging the two blocks of axes. -/
def swapBlocks (d : ι → ℕ) (e : κ → ℕ) :
    Relabel (Sum.elim d e) (Sum.elim e d) where
  e := Equiv.sumComm _ _
  dim := by rintro (_ | _) <;> rfl

namespace Priced

variable [ComparisonAPI] [Fintype ι] [Fintype κ] {d : ι → ℕ} {e : κ → ℕ}
  {C : DGCat.{0}} [Stable C] {B B' A : TriCat.{0}}
  {Γ : (ι → ℚ) → C.triCat ⥤ B} {Δ : (κ → ℚ) → B ⥤ A} {z : ι → ℂ} {w : κ → ℂ}

lemma run_stack (inner : Priced e Δ) (outer : Priced d Γ)
    (P : {p : Price A // p.Complete}) (hz : z ∈ upper) (hw : w ∈ upper) :
    (inner.stack outer).run P (Sum.elim z w) = outer.run (inner.run P w) z :=
  Subtype.ext (((inner.stack outer).model P).toView.eq (inner.stack_model outer P)
    (upper_pair hz hw))

lemma run_reframe (outer : Priced d Γ)
    {lv pm} (r : Reframe e d lv pm)
    (P : {p : Price B // p.Complete}) (hw : w ∈ upper) :
    (outer.reframe r).run P w = outer.run P (pm w) :=
  Subtype.ext (((outer.reframe r).model P).toView.eq ((outer.model P).reframe r) hw)

lemma run_eq (h : Priced d Γ) {Γ' : (ι → ℚ) → C.triCat ⥤ B'}
    (k : Priced d Γ') {P : {p : Price B // p.Complete}}
    {Q : {p : Price B' // p.Complete}}
    (t : ∀ x X, Tuned P.val ((Γ x).obj X) Q.val ((Γ' x).obj X))
    (hz : z ∈ upper) : h.run P z = k.run Q z :=
  Subtype.ext ((h.model P).toView.eq_of_tuned (k.model Q) t hz)

/-- If evaluations commute at the corners (up to objectwise iso),
the two pricing directions commute. -/
lemma swap {Γ' : (ι → ℚ) → B' ⥤ A} {Δ' : (κ → ℚ) → C.triCat ⥤ B'}
    (inner : Priced e Δ) (outer : Priced d Γ)
    (inner' : Priced d Γ') (outer' : Priced e Δ')
    (sq : ∀ x y X, Nonempty ((Δ y).obj ((Γ x).obj X) ≅ (Γ' x).obj ((Δ' y).obj X)))
    (P : {p : Price A // p.Complete}) (hz : z ∈ upper) (hw : w ∈ upper) :
    outer.run (inner.run P w) z = outer'.run (inner'.run P z) w := by
  apply Subtype.ext
  exact (inner.stack_model outer P).toView.eq_of_tuned
    ((inner'.stack_model outer' P).reframe (swapBlocks d e).reframe)
    (fun _ _ => Tuned.of_iso (sq ..)) (upper_pair hz hw)

end Priced
end OAI.NumberTheory.Langlands.Probe
