module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierAction
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Board

/-!
# Prescribed branch data in Section 13

For K, the indices of the two variables are `Bool`: true is s,
false is the d-th root of w. We preset d, a primitive root,
and the two depths. The depths S are of s and w (not of the root).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation Window

structure PrescribedBranch (K : Type) [Field K] where
  d : ℕ+
  ζ : K
  prim : IsPrimitiveRoot ζ d
  S : Bool → ℝ

namespace PrescribedBranch

variable {K : Type} [Field K] (a : PrescribedBranch K)

def e : Bool → ℕ+
  | true => 1
  | false => a.d

def omega (σ : K →+* ℂ) : Circle :=
  ⟨σ a.ζ, by
    have h := a.prim.map_of_injective σ.injective
    exact mem_sphere_zero_iff_norm.mpr (h.norm'_eq_one (NeZero.ne _))⟩

variable {ι : Type} (w : Board ι)

abbrev array : Reg ι := Reg.const _ (Fin a.d)

abbrev hub (X : Reg ι) : Reg ι := w.all.prod (a.array.prod X)

abbrev pane (X : Reg ι) : Reg ι := w.win.prod (a.array.prod X)

end PrescribedBranch

abbrev Spin := Bool → Circle

def bead (ω : Circle) {n d : ℕ} (l : Fin n) (j : Fin d) : Spin
  | true => sample l
  | false => ω ^ j.val

open Filter

variable {ι : Type} {K : Type} [Field K] (a : PrescribedBranch K) (w : Board ι)

/-- Phase for this sample, branch. Preferred ω is the image of ζ,
but useful also for reordering. -/
abbrev PrescribedBranch.ang (ω : Circle) (θ : Spin) (i : ι) (l : w.all i) (j : a.array (ι := ι) i) : Spin :=
  θ * bead ω l j

/-- Phase at any choice of indices at the limit. -/
def PrescribedBranch.angLim (u : Ultrafilter ι) (ω : Circle) (θ : Spin)
    (l : ∀ i, w.all i) (j : ∀ i : ι, a.array i) : Spin :=
  θ * limUnder (u : Filter ι) (fun i => bead ω (l i) (j i))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
