module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Group of motions in split coordinates. Use `z.1.toAdd` for the time (a real number),
`(Multiplicative.ofAdd t, g)` for construction. For the bundled inclusions and
projections use `ContinuousMonoidHom.inl`, `.inr`, `.fst`, `.snd`. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Product of the time line with a group, usually compact. -/
abbrev TimeGroup (G : Type*) := Multiplicative ℝ × G

namespace TimeGroup

variable {G H : Type*} [Monoid G] [Monoid H] [TopologicalSpace G] [TopologicalSpace H]

/-- The product with the identity on the time line. -/
def map (f : G →ₜ* H) : TimeGroup G →ₜ* TimeGroup H :=
  (ContinuousMonoidHom.id _).prodMap f

@[simp] theorem map_apply_fst (f : G →ₜ* H) (z : TimeGroup G) :
    (map f z).1 = z.1 := rfl

@[simp] theorem map_apply_snd (f : G →ₜ* H) (z : TimeGroup G) :
    (map f z).2 = f z.2 := rfl

@[simp] theorem map_mk (f : G →ₜ* H) (t : Multiplicative ℝ) (g : G) :
    map f (t, g) = (t, f g) := rfl

end TimeGroup

open Multiplicative

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]

@[fun_prop] theorem _root_.OAI.NumberTheory.Langlands.Continuous.toAdd {f : X → Multiplicative A} (hf : Continuous f) :
    Continuous (fun x => (f x).toAdd) := hf

@[fun_prop] theorem _root_.OAI.NumberTheory.Langlands.Continuous.ofAdd {f : X → A} (hf : Continuous f) :
    Continuous (fun x => ofAdd (f x)) := hf

end OAI.NumberTheory.Langlands
