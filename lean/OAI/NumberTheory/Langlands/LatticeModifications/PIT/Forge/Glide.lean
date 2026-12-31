module

public import OAI.NumberTheory.Langlands.LatticeModifications.EntryReceipt
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slider

/-!
# Horizontal abacus construction for a pair of edited factories
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace PIT.Forge

open Probe

variable {I : Type} {M : Machine I} {R : M.Revision}
variable {σ D D' ι ι' : Type} [Finite σ] [AddCommGroup D] [AddCommGroup D']
variable {p : σ → Forge M} {q : Revisions p R}
variable {B : Playbill M D ι} {C : Playbill (M.revise R) D' ι'}
variable {θ : σ → ℚ →+ Entry I D} {θ' : σ → ℚ →+ Entry I D'}
variable {φ : D →+ D'} {f : B.seeds.Map C.seeds} {r : ℝ}

/-- Canonical abacus at a wheel and stamp. -/
def Wheel.pane (x : Wheel p) (θ : σ → ℚ →+ Entry I D) (s : Stamp M) :
    Abacus M D (Line ℚ (dims p)) :=
  ⟨s,x.ruler θ⟩

private theorem tag (rel : ∀ a t, Entry.relabel φ (θ a t) = θ' a t)
    (v : σ → ℚ) :
    Entry.relabel φ (Atlas.tag 0 θ v) = Atlas.tag 0 θ' v := by
  simp [Atlas.tag, map_sum, rel]

variable [DialLaw]

theorem Wheel.valid {x : Wheel p} (h : x.Ok B.edict θ)
    (s : B.Setup) (b : B.edict.Basic) :
    (x.pane θ B.stamp).Valid B (B.edict.stencil 0 θ) 1 (.id _) :=
  Abacus.permanent_valid s (DialLaw.calibrated h b)

/-- Produce synchronized wheels under printable revision. -/
theorem Factory.slider
    (src : Factory p B.edict θ) (backs : ∀ a, (redo p q a).Backs (θ' a) C.edict)
    (b : B.edict.Basic) (c : C.edict.Basic) (s : B.Setup)
    (inc : (fence B.edict.toWharf).Includes (fence C.edict.toWharf))
    (slots : ∀ a, (p a).mark ≠ none → B.edict.st.F.slots = C.edict.st.F.slots)
    (skid : B.Skid C φ f)
    (prints : ∀ a, (p a).Prints B.edict.st (q a))
    (rel : ∀ a t, Entry.relabel φ (θ a t) = θ' a t)
    (scaled : (B.stamp.transfer R).Scaled C.edict.st r)
    (pos : 0 < r) :
    ∃ x : Wheel p,
      let y := x.dye (pastels M R) q
      let a := x.pane θ B.stamp
      let d := y.pane θ' (B.stamp.transfer R)
      x.Ok B.edict θ ∧ y.Ok C.edict θ' ∧
      a.Valid B (B.edict.stencil 0 θ) 1 (.id _) ∧
      d.Valid C (C.edict.stencil 0 θ') r f ∧
      Slider B C φ f a d := by
  obtain ⟨x,wx,wy⟩ := src.pair b backs fun a => (prints a).paints inc (slots a)
  refine ⟨x,?_⟩
  intro y a d
  have z : Slider B C φ f a d :=
    ⟨skid,rfl,DialLaw.twin wx b _ inc.covers,fun _ => tag rel _⟩
  have v := Wheel.valid wx s b
  exact ⟨wx,wy,v,⟨z.placed (v.loaded s) inc.filter inc.kit pos scaled,
    DialLaw.calibrated wy c⟩,z⟩

end PIT.Forge

end OAI.NumberTheory.Langlands.LatticeModifications
