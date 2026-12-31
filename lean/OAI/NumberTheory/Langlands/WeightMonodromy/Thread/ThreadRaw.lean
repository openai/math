module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
public import OAI.NumberTheory.Langlands.WireRows
public import OAI.NumberTheory.Langlands.Bose.Label
public import OAI.NumberTheory.Langlands.Tensor.Price.Eval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor MeasureTheory Filter

variable {K : Type} [Field K]

/-- The connector: dot product against the second sheet
placed at a relative offset `r` along the horizontal axis. -/
def connect {I : Type} [Fintype I] (r : ℝ)
    (x y : Sheet Space (I → K)) : Sheet Space K :=
  x.zipWith (y.place (pt r 0 + ·)) dotProduct

namespace Thermal

/-- A raw presentation on row `A`. `dn` is placed on the left, `up` on the right.
Both are relative to their respective endpoints of the connector gap. -/
@[ext]
structure Raw (T : Thermal K) (A : Row Wires) where
  dn : ∀ i : Index, T.Tag → Sheet Space (A.Raw i.n → K)
  up : ∀ i : Index, T.Tag → Sheet Space (A.Raw i.n → K)

variable (T : Thermal K) {A : Row Wires}

/-- Log price across gap `J` (raw width `sJ`), normalized. -/
def price (x y : T.Raw A) (J : ℝ) (i : Index) (w : T.Sample i) : EReal :=
  (T.p i w).cost (connect (i.s * J) (x.dn i (T.tag i w)) (y.up i (T.tag i w))) / i.s -
    ↑(J * logCard (A.Raw i.n))

/-- Aggregated exponential price. (For good inputs the prices here
will be finite, for every positive `J`, eventually in `i`.) -/
def Q (x y : T.Raw A) (J : ℝ) : ℝ :=
  limUnder omega.f fun i =>
    ∫ w, Real.exp ((T.price x y J i w).toReal / J) ∂(T.μ i)

namespace Raw

variable {T : Thermal K}

/-- Symmetric pair. -/
def pair (d : ∀ i : Index, T.Tag → Sheet Space (A.Raw i.n → K)) :
    T.Raw A := ⟨d,d⟩

instance : Zero (T.Raw A) :=
  ⟨pair fun _ _ => label 0 id⟩

@[simp] lemma dn_zero (i : Index) (t : T.Tag) :
    (0 : T.Raw A).dn i t = label 0 id := rfl

@[simp] lemma up_zero (i : Index) (t : T.Tag) :
    (0 : T.Raw A).up i t = label 0 id := rfl

def Supported (x : T.Raw A) : Prop :=
  ∀ᶠ i in omega.f, ∀ t, (x.dn i t).support ⊆ i.sites ∧ (x.up i t).support ⊆ i.sites

def Bounded (x y : T.Raw A) : Prop :=
  ∀ J : ℝ, 0 < J → ∃ C : ℝ, ∀ᶠ i in omega.f, ∀ w, T.price x y J i w ≤ C

/-- Admissibility: positions available, uniform partner equation
(self-connector asymptotically exact), both ends bounded in price. -/
structure Good (x : T.Raw A) : Prop where
  supported : x.Supported
  partner : ∀ J : ℝ, 0 < J → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in omega.f, ∀ w, T.price x x J i w ∈ Set.Icc (↑(-ε) : EReal) ε
  bounded_dn : x.Bounded 0
  bounded_up : Bounded 0 x

end Raw
end Thermal
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
