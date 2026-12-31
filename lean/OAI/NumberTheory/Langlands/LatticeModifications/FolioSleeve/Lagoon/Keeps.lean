module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum

/-!
# Reusing auxiliary multipliers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

namespace Lagoon
open Supply Vacuum Finset Filter Dust
open scoped Topology


open scoped Ac
variable {N : Ac.{0}} [Tensor N]

/-- On admitted auxiliary badge sets, emissions in any context are unchanged. -/
structure Keeps (cold : Badges → Prop) (w w₀ : Weave N Badge) : Prop where
  book : w.b = w₀.b
  vib {H} : (∀ j ∈ H, cold j) →
    w.car H = w₀.car H ∧ ∀ j ∈ H, ∀ k, ArrowEq (w.turn H j k) (w₀.turn H j k)

variable {cold} {w w₀ : Weave N Badge} (h : Keeps cold w w₀)

omit [Tensor N] in
private lemma ext {V E : Type} {p q : Problem N V E}
    (hx : p.X = q.X) (hy : p.Y = q.Y) (hs : p.src = q.src)
    (k : ∀ i j, ArrowEq (p.leg i j) (q.leg i j)) : p = q := by
  rcases p with ⟨_,_,_,p⟩
  rcases q with ⟨_,_,_,q⟩
  cases hx; cases hy; cases hs
  exact congrArg _ (show p = q from funext fun i => funext fun j => (k i j).eq)

omit [Tensor N] in
private lemma loss_eq {X Y X' Y' : N} {f : Mor X Y} {g : Mor X' Y'} (a : ArrowEq f g)
    (c : Cost N) : c.loss f = c.loss g := by cases a; rfl

include h

lemma Keeps.emit {H} (s : ∀ j ∈ H, cold j) {j} (y : j ∈ H) (A B k) :
    ArrowEq (w.emit A B H j k) (w₀.emit A B H j k) := by
  obtain ⟨r,t⟩ := h.vib s
  refine ((t _ y k).wl (by rw [h.book])).seq ?_
  unfold Mill.term
  rw [h.book,r]
  exact .rfl

lemma Keeps.emit_loss {j} (s : cold j) (A B k) (c : Cost N) :
    c.loss (w.emit A B {j} j k) = c.loss (w₀.emit A B {j} j k) :=
  loss_eq (h.emit (by simpa using s) (mem_singleton_self j) A B k) _

lemma Keeps.square (A) {n} (j : Fin n → Badges) (s : ∀ i, cold (j i)) :
    w.square A (univ.image j) j = w₀.square A (univ.image j) j := by
  have a : ∀ z ∈ univ.image j, cold z := forall_mem_image.mpr fun i _ => s i
  have term (Y) : w.term Y (univ.image j) = w₀.term Y (univ.image j) := by
    rw [Mill.term,Mill.term,h.book,(h.vib a).1]
  exact ext (funext fun _ => term _) (funext fun _ => term _) rfl fun _ _ =>
    h.emit a (mem_image_of_mem _ (mem_univ _)) _ _ _

end Lagoon
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

