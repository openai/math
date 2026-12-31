module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Rays
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route

/-!
# Vertex and edge observations

We use a projection `lab : G → L` to layout labels. It can be the
identity, but in Jordan we may use coarse labels for one scale.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr

variable {V A G L ι κ : Type}

def Side.band (Q : Side L) : Band L :=
  (Band.Ico Q.I.lo Q.I.hi).onLabels Q.S

def Meshed.part (Q : Meshed L ι) (z : Q.Vert) : Band L :=
  Band.one (Q.label z) (Q.seg z).lo (Q.seg z).hi

def mask (lab : G → L) (Q : Meshed L ι) (z : Q.Vert) : Band G :=
  (Q.part z).comap lab

/-- Equicardinal fibres. -/
structure UniformLabels (lab : G → L) : Prop where
  onto : Function.Surjective lab
  size (l : L) : Nat.card {g // lab g = l} * Nat.card L = Nat.card G

/-- Route agrees at active places with the World data. -/
structure Routed (W : World V A G) (lab : G → L) (P : Route V L) : Prop
    extends UniformLabels lab where
  ordinary : P.active ⊆ W.ordinary
  weights : P.n = W.n
  logs : ∀ v ∈ P.active, P.logP v = W.L v
  frob : ∀ v ∈ P.active, ∀ g, lab (W.frob v g) = P.frob v (lab g)

variable {C : Ac} [Abel C] [Fintype V]
variable (D : Diagram C V A G) (W : World V A G) (x : A → ℝ) (a : V → ℝ)
variable (lab : G → L)

/-- Observe a vertex, to depths `t`. -/
def vertex (w : ℝ) (Q : Meshed L ι) (t : V → ℝ)
    (z : Q.Vert) : Sb (D.box x a) :=
  row D W x a w (mask lab Q z) t

open Classical in
def edge (P : Route V L) (Q : Meshed L ι) (R : Meshed L κ)
    (z : Q.Vert) (h : R.Vert) : Sb (D.box x a) :=
  row D W x a (Q.lowOrd P.d) (mask lab Q z)
    (fun v => if P.Link Q R z h v then P.depth Q R.toSide z v else 0)

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
