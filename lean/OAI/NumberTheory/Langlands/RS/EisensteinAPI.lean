module

public import OAI.NumberTheory.Langlands.RS.Moderate
public import OAI.NumberTheory.Langlands.RS.Packet
public import OAI.GroupTheory.Langlands.LeftActionCosets
public import OAI.NumberTheory.Langlands.MGL.Two
public import OAI.NumberTheory.Langlands.MGL.WhittakerCoeff
public import OAI.NumberTheory.Langlands.GlobalCharacter

/-!
# Binary Eisenstein series in a convergence chamber: interface

For the padding/zigzag argument replacing general unequal-rank FE.
Sum over rational cosets of the **lower** binary parabolic.
Only a bound at high real exponent is needed; normalization is expressed
as the plain factor `|det(first block)|⁻ᶻ`. A cutoff hypothesis on sections
ensures nonvanishing of Whittaker periods. No continuation of Eisenstein
series is needed here.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.RS

open GroupTheory.Langlands

open _root_.MeasureTheory Filter Topology MGL

variable {a b n : ℕ} {F : Type} [Field F] [NumberField F] {A : Family n F}
variable (h : a+b=n)

local notation "s" => Blocks.bin a b h
local notation "P" => Blocks.lower s
local notation "G" => MGL n (Adele F)

/-- Rational covariance and section bound locally uniform when varying one vector. -/
structure GoodSection (z : ℝ) (φ : Realization A) : Prop where
  rat (x) (γ : P F) (g) : φ x (rat γ * g) = φ x g
  bound [DecidableEq (Place F)] (x) (v) (y) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y' in 𝓝 y,
      ∀ p : P (Adele F), ∀ k ∈ adelK n F,
        ‖φ (Function.update x v y') (p.1 * k)‖ ≤
          C * detNorm ((s).lowerProj p false) ^ (-z)

/-- Local bump stability: on each local flag space there is a real cutoff at any point,
supported in any prescribed open neighborhood, which may be multiplied into sections. -/
def HasCutoffs (φ : Realization A) : Prop :=
  ∀ (v : Place F) (U : Set (MGL n v.Comp)), IsOpen U →
    (∀ (p : P v.Comp) (g), g ∈ U → p.1 * g ∈ U) →
    ∀ g₀ ∈ U,
      ∃ t : MGL n v.Comp → ℝ, Continuous t ∧
        (∀ (p : P v.Comp) (g), t (p.1 * g) = t g) ∧
        (∀ g, t g ≠ 0 → g ∈ U) ∧ t g₀ ≠ 0 ∧
        (∀ x, ∃ y, ∀ g, φ y g = t (eval v g) * φ x g)

/-- Period over the two upper-unitriangular groups in the Levi. -/
def leviPeriod (ψ : AddCharacter (Adele F)) (f : G → ℂ) : ℂ :=
  ∫ u : unip a (Adele F) × unip b (Adele F),
    f (block₂ a b h (u.1.val, u.2.val)) * (ψ.whit u.1)⁻¹ * (ψ.whit u.2)⁻¹
    ∂((unipDHaar a F).prod (unipDHaar b F))

/-- Properties needed of the summed Eisenstein realization. -/
structure IsEisenstein (φ E : Realization A) : Prop where
  sum (x g) : HasSum (fun q : MGL n F ⧸ P F => φ x (rat (leftOut q) * g)) (E x g)
  moderate (x) : IsModerate (E x)
  eigen {x c} : SplitEigen c (φ x) → SplitEigen c (E x)
  restricted {vac} : φ.Restricted vac → E.Restricted vac
  generic {ψ : AddCharacter (Adele F)} : ψ.IsGlobal → HasCutoffs h φ →
    (∃ x, leviPeriod h ψ (φ x) ≠ 0) →
    ∃ x, whittakerCoeff ψ (E x) 1 ≠ 0

/-- Sum seeds with a sufficiently strong power bound. -/
class HaveEisenstein (F : Type) [Field F] [NumberField F] : Prop where
  exists_eisenstein {a b n : ℕ} (h : a+b=n) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ z : ℝ in atTop, ∀ {A : Family n F} {φ : Realization A},
      GoodSection h z φ → ∃ E, IsEisenstein h φ E

end OAI.NumberTheory.Langlands.RS
