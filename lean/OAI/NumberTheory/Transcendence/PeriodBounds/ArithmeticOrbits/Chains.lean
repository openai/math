module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Certificates
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Flags
public import OAI.NumberTheory.Transcendence.Groups.VecSpan
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem

/-!
# A chain with row

Syntax for *Arithmetic estimates* §7.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open Filter Matrix Module MarkedSystems Groups FlagInterpolation

/-- A chain and a row (integrally extended from the saturated quotient). -/
structure Reed (I : Type) where
  P₀ : Submodule ℚ (I → ℚ)
  P : Submodule ℚ (I → ℚ)
  e : I → ℤ

variable {I : Type}

structure Low [Fintype I] (k : ℕ → ℝ) (r : ℕ → Reed I) : Prop where
  lower : SubpowerHeightSpace atTop k (fun n => (r n).P₀)
  upper : SubpowerHeightSpace atTop k (fun n => (r n).P)
  row (i : I) : Quiet atTop k (fun n => (r n).e i)

namespace Reed

variable (r : Reed I)

def q := finrank ℚ r.P - finrank ℚ r.P₀

def below := vecSpan (algebraMap ℚ ℂ) r.P₀

def above := vecSpan (algebraMap ℚ ℂ) r.P

/-- Preimage of induced subspace on the complex subquotient. -/
def step (V : Submodule ℂ (I → ℂ)) :=
  (V ⊓ r.above) ⊔ r.below

def dim (V : Submodule ℂ (I → ℂ)) : ℕ :=
  finrank ℂ (r.step V) - finrank ℂ r.below

/-- Sum of indices of the induced filtration. -/
def h (F : Tape ℂ I) : ℤ :=
  ∑ᶠ p, p * ((r.dim (F p) : ℤ) - r.dim (F (p+1)))

variable [Fintype I]

structure Chain : Prop where
  le : r.P₀ ≤ r.P
  pos : 0 < r.q
  ann : ∀ v ∈ r.P₀, (fun i => (r.e i : ℚ)) ⬝ᵥ v = 0

def GeneratesModulo (c : ℕ) (S : Set (I → ℚ_[2])) : Prop :=
  ∀ u : I → ℚ_[2], IntegralAtTwo u → (∀ v ∈ dyad r.P₀, u ⬝ᵥ v = 0) →
    ∃ t ∈ Submodule.span ℤ_[2] S, ∀ v ∈ dyad r.P, (c : ℚ_[2]) * (u ⬝ᵥ v) = t ⬝ᵥ v

variable [DecidableEq I]

structure Stable (Γ : Subgroup (GL I ℚ_[2])) : Prop where
  lower : ∀ g ∈ Γ, ∀ v ∈ dyad r.P₀, g.val *ᵥ v ∈ dyad r.P₀
  upper : ∀ g ∈ Γ, ∀ v ∈ dyad r.P, g.val *ᵥ v ∈ dyad r.P

def translate (g : GL I ℚ_[2]) : I → ℚ_[2] :=
  (fun i => (r.e i : ℚ_[2])) ᵥ* g.val

def rows (Γ : Subgroup (GL I ℚ_[2])) : Set (I → ℚ_[2]) :=
  r.translate '' (Γ : Set (GL I ℚ_[2]))

structure Chosen (Γ : Subgroup (GL I ℚ_[2])) (g : Fin r.q → GL I ℚ_[2]) : Prop where
  mem : ∀ i, g i ∈ Γ
  generates : ∀ u ∈ r.rows Γ, ∃ t ∈ Submodule.span ℤ_[2] (Set.range (r.translate ∘ g)),
    ∀ v ∈ dyad r.P, u ⬝ᵥ v = t ⬝ᵥ v

end Reed

def tiny (B : ℝ) (M : Matrix I I ℂ) := ∀ i j, ‖M i j‖ ≤ B

variable [Fintype I] [DecidableEq I]

structure Plays (k : ℕ → ℝ) (r : ℕ → Reed I) (Γ : ℕ → Subgroup (GL I ℚ_[2])) : Prop where
  low : Low k r
  chain : ∀ᶠ n in atTop, (r n).Chain
  stable : ∀ᶠ n in atTop, (r n).Stable (Γ n)
  spans : ∃ c : ℕ → ℕ, Quiet atTop k (fun n => (c n : ℝ)) ∧
    ∀ᶠ n in atTop, 0 < c n ∧ (r n).GeneratesModulo (c n) ((r n).rows (Γ n))

def into (B : ℝ) (V W : Submodule ℂ (I → ℂ)) : Prop :=
  ∃ M : Matrix I I ℂ, tiny B (M - 1) ∧ ∀ v ∈ V, M *ᵥ v ∈ W

/-- Symmetric flag perturbation. -/
def near (B : ℝ) (F J : Tape ℂ I) : Prop :=
  ∀ p, into B (F p) (J p) ∧ into B (J p) (F p)

def byCols (M : Matrix I I ℂ) (V : Submodule ℂ (I → ℂ)) : Prop :=
  ∃ S : Set I, V = Submodule.span ℂ (M.col '' S)

namespace Reed
variable (r : Reed I)

def Framed (B : ℝ) (F : Tape ℂ I) : Prop :=
  ∃ g : GL I ℂ, tiny B g.val ∧ tiny B (g⁻¹).val ∧
    byCols g.val r.below ∧ byCols g.val r.above ∧ ∀ p, byCols g.val (F p)

/-- Sub-mixed Hodge structures; ranges on the quotient. -/
structure Hears (a : ℕ) (X : MHS I) : Prop where
  sub_lower : X.IsSub r.below
  sub_upper : X.IsSub r.above
  weight_lo : r.step (X.W (-(a:ℤ) - 1)) = r.below
  weight_hi : r.step (X.W a) = r.above
  hodge_lo : r.step (X.F (-(a:ℤ))) = r.above
  hodge_hi : r.step (X.F ((a:ℤ)+1)) = r.below

/-- Site-specific hypotheses: dormant and replacement active flag. -/
structure Soft (a : ℕ) (B : ℝ) (X : MHS I) (J : Tape ℂ I) : Prop where
  hears : r.Hears a X
  anti : Antitone J
  frame : r.Framed B J
  kills : ∀ v ∈ J 1, v ∈ r.above → (fun i => (r.e i : ℂ)) ⬝ᵥ v = 0

end Reed

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
