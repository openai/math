module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Coeff
public import OAI.NumberTheory.Langlands.EN.Shift
public import OAI.NumberTheory.Langlands.PrimeDefs

/-!
# Coefficient and temperature condition for winding payment

Measurement prime `p`, reading at coefficient prime `ℓ`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands

open Lab EN

/-- Read `z + A y`. -/
def graph (D E : ALab finiteKit) (A : D →+ E) :
    Piece (D.prod E).lab E.lab :=
  (Piece.snd D.lab E.lab).pull (shear (A := D.lab) E ⟨A, trivial⟩)

@[simp] lemma graph_apply (D E : ALab finiteKit) (A : D →+ E) (y : D) (z : E) :
    graph D E A (y,z) = (z + A y : E) := rfl

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Budget parameter: `c` at `ℓ`, degree-valuation bound otherwise. -/
def budget (ℓ : ℕ) (c : ℝ) (p : Nat.Primes) (K : GField) : ℝ :=
  if p.val = ℓ then c else 10 + 2 * (padicValNat p K.d : ℝ)

/-- Conditions for winding with budget `T`, speed `L`. Readings use
`A` at **inverse** label. At the coefficient prime we impose a
coefficient realization condition (in the forward variable `σ`). -/
structure Safe (M : ZpMatRep ℓ (AbsGal ℚ) ι) (c : ℝ)
    (p : Nat.Primes) (K : GField) (m : ℕ) (T L : ℝ)
    (D E : ALab finiteKit) (A : K.G → D →+ E) : Prop where
  m_pos : 0 < m
  T_pos : 0 < T
  L_pos : 0 < L
  killD (x : D) : ℓ^m • x = 0
  killE (x : E) : ℓ^m • x = 0
  nontrivial : 1 < Nat.card E
  bound : budget ℓ c p K * L * logPrime p / Real.sqrt (Real.log (Nat.card E)) ≤ T
  carries (hp : p.val = ℓ) {σ τ} : K.proj σ = K.proj τ → M.red m σ = M.red m τ
  coeff (hp : p.val = ℓ) :
    ∃ u : Matrix ι ι (ZMod (ℓ^m)) →+ (D →+ E), ∀ σ, A (K.proj σ) = u (M.red m σ)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
