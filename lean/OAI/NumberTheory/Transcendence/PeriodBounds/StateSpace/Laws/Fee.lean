module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.PrefixProjection

/-!
# Transfer fees through rotations and projection — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

/-- Lipschitz test with convex sublevels. -/
structure Fee {X : Type*} [MetricSpace X] [Space X] (K : NNReal) (f : X → ℝ) : Prop where
  lip : LipschitzWith K f
  convex (b : ℝ) : Geoconvex {x | f x ≤ b}

section
variable [Digit] {A : Arena} {ι Y : Type} {R j n : ℕ}

/-- Controlled translation using one fresh hot spectator, followed by a permutation. -/
def poolTurn {X : Type} [AddCommGroup X] [Alphabet Y]
    (u : ℝ) (p : Equiv.Perm X) (x : A X) (f : Y → X) : A (Y × X) :=
  run (Equiv.prodCongr (Equiv.refl Y) p) (run (shear f) (A.anchor Y u ⊠ x))

def rawPile [Finite ι] (t : Therm) (v : A (innerLabels ι R)) (j n : ℕ) :
    A (box (StateBlocks j × ι) n) :=
  (radial n).pile (fun _ => raw t v n)

variable [A.Fold]

def WithPool [Finite ι] (K : NNReal) (t : Therm) (v : A (innerLabels ι R))
    (p : Equiv.Perm (box (StateBlocks j × ι) n))
    (f : A (box ι n) → ℝ) (b : ℝ) : Prop :=
  ∀ (Y : Type) [Alphabet Y],
    ∃ f' : A (Y × box (StateBlocks j × ι) n) → ℝ,
      Fee K f' ∧
      (∀ x, f ((radial n).fold 0 j x) ≤ f' (A.anchor Y t.u ⊠ x)) ∧
      ∀ z, f' (poolTurn t.u p (rawPile t v j n) z) ≤ b

open scoped Kronecker in
def StableFee [Fintype ι] (K : NNReal) (t : Therm) (r : Lights ι) (h : Matrix ι ι ℝ)
    (v : A (innerLabels ι R)) (f : (n : ℕ) → A (box ι n) → ℝ) (b : ℝ) : Prop :=
  ∀ j, ∀ g ∈ r j, ∃ p,
    BatchCode (((1 : Matrix (StateBlocks j) (StateBlocks j) ℝ) ⊗ₖ h) * g) p ∧
    ∀ ε > 0, ∀ᶠ n in atTop, WithPool K t v (p n) (f n) (b + ε)

end

class FeeLaw : Prop where
  fee_prefixProject [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι] {h : Matrix ι ι ℝ} (hh : |h.det| = 1)
      {r : Lights ι} (hr : NaturalPrefixActions r) {R : ℕ} {v : A (innerLabels ι R)}
      (hv : Heats t v) {K : NNReal} {f : (n : ℕ) → A (box ι n) → ℝ}
      (hf : ∀ n, Fee K (f n)) {b : ℝ} (hs : StableFee K t r h v f b) :
    ∀ ε > 0, ∀ᶠ n in atTop, f n (((bulb t r v).act h).rho n) ≤ b + ε

export FeeLaw (fee_prefixProject)

class FeeFacts : Prop where
  feeLaw : FeeLaw

attribute [instance] FeeFacts.feeLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
