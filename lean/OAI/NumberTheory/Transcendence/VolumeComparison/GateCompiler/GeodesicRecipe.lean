module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Plan
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.HodgeVariation

/-!
# Stencil recipe

Bare geodesic mesh recipe. Credits `OAI.NumberTheory.Transcendence.Schanuel.Pairing.Read`
(mesh compilation and sealing; see also `Pairing.ExprApprox`),
plus credits as in `Plan`. Here interpolation times can vary
with cloud index, hence through-cloud scores.

`Stencil` file for mesh interpretation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Stencil

open OAI.NumberTheory.Transcendence.Schanuel
open scoped unitInterval

variable {ι : Type} {α : Type*}

def raise (p : Sheet ι α) (t : ι → ℝ) : Sheet ι α :=
  p.map fun a => (a.1, a.2 + t)

def mosaic (n : ℕ) (δ : ℝ) (p q : Sheet ι α) (u : ι → I) : Sheet ι α :=
  Pairing.Term.chain (fun j =>
    (raise p (fun i => u i * (((j:ℝ)-n)*δ))).inf
      (raise q (fun i => ((u i:ℝ)-1)*(((j:ℝ)-n)*δ)))) (2*n)

def clippedMesh (o : α) (w : ℝ) (n : ℕ) (δ : ℝ) : Rope ι α → Sheet ι α
  | .leaf a => Pairing.Term.guard (o,0) w (.leaf (a,0) 0)
  | .seg u x y =>
    (mosaic n δ (clippedMesh o w n δ x) (clippedMesh o w n δ y) u).guard (o,0) w

/-- Padding leaves are allowed on the outer guard:
adding meets with its upper bound leaf. -/
inductive Padded (o : α) (r : ℝ) (p : Sheet ι α) : Sheet ι α → Prop
  | refl : Padded o r p p
  | step (q : Sheet ι α) (ih : Padded o r p (q.guard (o,0) r)) :
      Padded o r p ((q.inf (.leaf (o,0) r)).guard (o,0) r)

/-- Constants of the recipe in R units; w the chosen width. -/
structure MeshScale (ε : ℝ) (w : ℕ) where
  n : ℕ
  pitch : ℝ
  pos : 0 < pitch
  le : pitch ≤ ε
  reach : n * pitch = (w : ℝ) + w

end OAI.NumberTheory.Transcendence.VolumeComparison.Stencil
