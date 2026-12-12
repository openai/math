module

public import OAI.NumberTheory.Transcendence.Exponential.Braid.Mask
public import OAI.NumberTheory.Transcendence.MatrixApprox.Defs

/-!
# Clean approximations for exponential circuits

Abstraction of P4 §13's clean seams in a simplified regime: a pair of
gates, approximated up to low rank and tiny error by *clean* operators
after gauge change. Unlike the deeper circuits considered in the manuscript,
we work at the level of the composite gate of each phase (available here
thanks to simplifications of probes, island locations, and readout).

Clean states are indexed by:

* a label `I` read subject to a `Mask`;
* a small workspace `M` with slot taking values in `K`;
* a large spine `Z`, communicating through a small port `P`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Braid

open MatrixApprox

open scoped Classical in
/-- Port decomposition of a sharp gate. The label and slot are preserved;
at a given slot, dependence on the label is only via its read.
(Instantiate with a constant slot function if allowing all transitions in `M`.) -/
def Ported {X I M Z K R : Type}
    (slot : M → K) (read : K → I → R) (b : ℝ)
    (g : X → Matrix (I × M × Z) (I × M × Z) ℂ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P), logCard P ≤ b ∧
  ∃ (U : P → X → R → Matrix M M ℂ) (V : P → Matrix Z Z ℂ),
    ∀ x i' m' z' i m z, g x (i', m', z') (i, m, z) =
      if i' = i ∧ slot m' = slot m then
        ∑ p, U p x (read (slot m) i) m' m * V p z' z
      else 0

/-- Nearness of both gates to a clean pair in compatible gauges. A payload `a`,
total payload `N`, absolute rank `r`, log error `h`; payload measured in nats. -/
def CleanNear (s n : ℕ) (a N r h : ℝ)
    {S X Y : Type} [Fintype S] (ga : X → Matrix S S ℂ) (gb : Y → Matrix S S ℂ) : Prop :=
  ∃ (I M Z K : Type) (_ : Fintype I) (_ : Fintype M) (_ : Fintype Z)
      (slot : M → K) (L : Mask n I K),
    logCard I ≤ N * (1 + (s : ℝ) ^ (-30 : ℤ)) ∧
    logCard M ≤ N / (s : ℝ)^30 ∧
    L.Valid s a N ∧
    ∃ (A : X → Matrix (I × M × Z) (I × M × Z) ℂ)
      (B : Y → Matrix (I × M × Z) (I × M × Z) ℂ)
      (g₀ g₁ g₂ : Coord (I × M × Z) S ℂ),
      Ported slot L.front (√N / (s : ℝ)^30) A ∧
      Ported (fun _ => ()) (fun _ => L.back) (√N / (s : ℝ)^30) B ∧
      (∀ x, Near r h (ga x) (g₁.inv * A x * g₀.mat)) ∧
      (∀ y, Near r h (gb y) (g₂.inv * B y * g₁.mat))

end OAI.NumberTheory.Transcendence.Exponential.Braid
