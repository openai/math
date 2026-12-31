module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.State

/-!
# The whole background

In Paper 3, one reads the union of word-wise backgrounds into a model
on new wires indexed in bijection with the old wires. This file gives
the background union as an algebra. It also provides the simple relabeling
of a pool under an equivalence of wire labels, so the position and
support indices don't change.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

universe u

variable {k W : Type u} [CommRing k] {P : Pool W} {M : Type u} {m : M → Model k P}

namespace Background

variable (B : Background m)

open scoped Classical

/-- Whole background. -/
def backdrop : Subalgebra k (Families m) where
  carrier := {x | ∃ s, x ∈ B.bg s}
  add_mem' := by
    rintro _ _ ⟨s,h⟩ ⟨t,i⟩
    exact ⟨s ∪ t, add_mem (B.mono Finset.subset_union_left h)
      (B.mono Finset.subset_union_right i)⟩
  mul_mem' := by
    rintro _ _ ⟨s,h⟩ ⟨t,i⟩
    exact ⟨s ∪ t, mul_mem (B.mono Finset.subset_union_left h)
      (B.mono Finset.subset_union_right i)⟩
  algebraMap_mem' x := ⟨∅, (B.bg ∅).algebraMap_mem x⟩

theorem bg_backdrop (s) : B.bg s ≤ B.backdrop := fun _ h => ⟨s,h⟩

/-- Read the entire background. -/
def evaluate (a : M) : B.backdrop →ₐ[k] (m a).R :=
  (Pi.evalAlgHom k _ a).comp B.backdrop.val

/-- Movement on the entire background. -/
def moveBackdrop (p : P.Move) : B.backdrop →ₐ[k] B.backdrop where
  toFun x :=
    ⟨moveFamily m p x, by
      obtain ⟨s,h⟩ := x.prop
      exact ⟨_, B.move p h⟩⟩
  map_zero' := Subtype.ext (funext fun a => map_zero ((m a).move p))
  map_one' := Subtype.ext (funext fun a => map_one ((m a).move p))
  map_add' x y := Subtype.ext (funext fun a => map_add ((m a).move p) _ _)
  map_mul' x y := Subtype.ext (funext fun a => map_mul ((m a).move p) _ _)
  commutes' x := Subtype.ext (funext fun a => ((m a).move p).commutes x)

theorem evaluate_moveBackdrop (p : P.Move) (x) (a) :
    B.evaluate a (B.moveBackdrop p x) = (m a).move p (B.evaluate a x) := rfl

end Background

namespace Stage

variable (B : Stage m)

theorem env_backdrop : B.env ≤ B.backdrop := by
  intro _ h
  obtain ⟨s,_,h⟩ := h
  exact ⟨s,h.bg⟩

theorem chart_backdrop : B.chartAlg ≤ B.backdrop := by
  intro _ h
  obtain ⟨s,h⟩ := h
  exact ⟨s,h.bg⟩

def toBackdrop : B.Chart →ₐ[k] B.backdrop :=
  Subalgebra.inclusion B.chart_backdrop

theorem evaluate_toBackdrop (a) (x) :
    B.evaluate a (B.toBackdrop x) = B.read a x := rfl

variable {B} (A : B.State)

def State.toBackdrop : A.R →ₐ[k] B.backdrop :=
  Subalgebra.inclusion (A.safe.trans B.env_backdrop)

theorem State.toBackdrop_incl (x) :
    A.toBackdrop (A.incl x) = B.toBackdrop x := rfl

end Stage

namespace Pool

variable {W' : Type u} (P : Pool W) (e : W ≃ W')

/-- Change the wire labels by an equivalence. -/
@[implicit_reducible]
def relabel : Pool W' :=
  { P with
    wire := e ∘ P.wire
    fiber v := by obtain ⟨w,rfl⟩ := e.surjective v; simpa using P.fiber w }

/-- Identification of movements through wire relabeling. -/
def relabelMove : P.Move ≃* (P.relabel e).Move where
  toFun p := p.relabel e
  invFun p := ⟨p.emb, fun i => e.injective (p.keeps i)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem relabelMove_apply (p i) :
    (P.relabelMove e p) i = p i := rfl

@[simp] theorem relabelMove_symm_apply (p i) :
    ((P.relabelMove e).symm p) i = p i := rfl

end Pool

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
