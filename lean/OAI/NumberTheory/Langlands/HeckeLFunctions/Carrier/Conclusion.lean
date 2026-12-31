module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Breeze
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Pauli

/-! Results on carrier height: basic bounds and the nuclear inequality. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open Analysis.Langlands

open FundamentalCurve Forms _root_.CategoryTheory TimeGroup
open scoped Ac
attribute [local instance low] InnerProductSpace.complexToReal

variable {n : ℕ}

section
variable {J : Type} [Group J] [TopologicalSpace J] (H : Harmonic J)

/-- Bounds on γ = carrier height seminorm. `motion` uses any positive
lower and upper bounds, in particular minimum and maximum. -/
structure Bounds (γ : Seminorm ℝ (Tens n H)) : Prop where
  projective (t) : γ t ≤ ‖t‖
  trace (t) : ∑ i, |(wtT H.quat t).1 i| ≤ γ t
  motion (b : Fin n → TimeGroup J) {a c : ℝ} (a0 : 0 < a) (c0 : 0 < c)
    (mn : ∀ i, a ≤ scale (b i)) (mx : ∀ i, scale (b i) ≤ c) (t) :
    a * γ t ≤ γ (PSquare.map (blow H b) t) ∧ γ (PSquare.map (blow H b) t) ≤ c * γ t
  nuclear (t) (p : PairIdx n) :
    pauli ((wtT H.quat t).1 p.i) ((wtT H.quat t).1 p.j) ‖(wtT H.quat t).2 p‖ ≤ γ t

namespace Bounds

variable {H} {γ : Seminorm ℝ (Tens n H)} (h : Bounds H γ)
include h

theorem four (t) (p : PairIdx n) :
    4 * ‖(wtT H.quat t).2 p‖ ≤ γ t :=
  (pauli_ge ..).trans (h.nuclear t p)

theorem weight (t) : ‖wtT H.quat t‖ ≤ γ t := by
  refine max_le ((pi_norm_le_iff_of_nonneg (apply_nonneg γ _)).2 fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (apply_nonneg γ _)).2 fun p => ?_)
  · refine le_trans ?_ (h.trace t)
    exact Finset.single_le_sum (f := fun i => |(wtT H.quat t).1 i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  · linarith [h.four t p, apply_nonneg γ t]

theorem radical {t} (hz : γ t = 0) : wtT H.quat t = 0 :=
  norm_eq_zero.mp (le_antisymm ((h.weight t).trans_eq hz) (norm_nonneg _))

end Bounds
end

variable {k : Type} [Field k] [Points k]
  {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {D : Dock T k} [D.U.W.Laws]

/-- Wire carrier conclusion for any full mosaic.
`colors`+`scalars` ensure the setup of the price functions,
rationality and scalars (legs by mosaic axis degrees).
Embedding into individual stabilities via unary vector placements
is specified in `door`. `system` gives validity, existence of
anchor, γ by infimum (see `System.glb`).
-/
structure Report (d : D.Valid) (u : Aim D)
    (M : Mosaic T n) (P : Plane M.S k n D.U.K.H) : Prop where
  colors : P.r = M.colors
  scalars : P.D.scalar = D.k₀
  door : Door d u M P
  valid : P.Valid
  system : System P.disks
  bounds : Bounds D.U.H P.height

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
