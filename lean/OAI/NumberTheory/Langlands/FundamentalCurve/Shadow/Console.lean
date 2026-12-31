module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pool.Word
public import OAI.NumberTheory.Langlands.TensorCoherence

/-!
# Pool ring from a tensor category: definitions

A faithful Console presents the operator algebra as the direct union
of finite tensor endomorphism algebras. We use arbitrary shaped words
and require the presentation compatible with explicit tensor coherence.

We totalize by falling back to a trivial console (degenerate, not in
general faithful). So word bounds can be maintained unconditionally.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

open scoped Ac

variable {k : Type} [CommRing k]
variable {V : Type} {C : Ac.{0}} [Tensor C]

/-- Presentation of a model on a pool. -/
structure Console (P : Pool V) (label : V → C) (sm : k → (X : C) → Mor X X) where
  model : Model k P
  put : (w : P.Word) → Mor (w.ctx.eval label) (w.ctx.eval label) → model.R
  mem (w f) : put w f ∈ model.onWord w.rows
  exists_put (w : P.Word) {x} : x ∈ model.onWord w.rows → ∃ f, put w f = x
  aid (w) : put w (aid _) = 1
  add (w f g) : put w (f + g) = put w f + put w g
  seq (w f g) : put w (f ≫ₐ g) = put w g * put w f
  scalar (w a) : put w (sm a _) = algebraMap k model.R a
  pair (w v : P.Word) (h) (f : Mor (w.ctx.eval label) _) (g : Mor (v.ctx.eval label) _) :
    put (w.pair v h) (f ⊗ₐ g) = put w f * put v g
  move (w) (p) (f) : model.move p (put w f) = put (w.move p) f
  coh {w v : P.Word} (e : w.ctx.Iso v.ctx) (h : ∀ i, v.slot (e i) = w.slot i) (f) :
    put v ((e.coh label).inv ≫ₐ f ≫ₐ (e.coh label).hom) = put w f

namespace Console

variable (P : Pool V) (label : V → C) (sm : k → (X : C) → Mor X X)

variable {P label sm} in
@[expose] def Faithful (D : Console P label sm) : Prop := ∀ w, Function.Injective (D.put w)
attribute [local instance] Classical.propDecidable


instance : Nonempty (Console P label sm) := by
  exact ⟨{
    model := {
      R := Unit
      onWord _ := {
        carrier := Set.univ
        add_mem' := fun _ _ => trivial
        mul_mem' := fun _ _ => trivial
        algebraMap_mem' := fun _ => trivial }
      mono := fun _ _ _ => le_rfl
      cover _ := ⟨∅, trivial⟩
      commute _ _ _ := rfl
      move _ := AlgHom.id _ _
      move_mem _ _ := trivial
      move_congr _ _ := rfl
      move_one _ := rfl
      move_mul _ _ _ := rfl }
    put _ _ := ()
    mem _ _ := trivial
    exists_put _ _ _ := ⟨0,rfl⟩
    aid _ := rfl
    add _ _ _ := rfl
    seq _ _ _ := rfl
    scalar _ _ := rfl
    pair _ _ _ _ _ := rfl
    move _ _ _ := rfl
    coh _ _ _ := rfl }⟩

/-- Deterministic console, faithful if possible. -/
def chosen : Console P label sm :=
  if h : ∃ D : Console P label sm, D.Faithful then h.choose else Classical.arbitrary _

theorem faithful_chosen (h : ∃ D : Console P label sm, D.Faithful) :
    (chosen P label sm).Faithful := by
  rw [chosen, dite_eq_left h]; exact h.choose_spec

