module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ShiftedGrids
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Theta
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MatrixCosts

/-!
# The theta matrix

Specifications for Lemma F.17 of *Arithmetic estimates* and theta identities, covering also
*p-adic Schanuel* appendix. On a fractional fiber `gate` is a (frequency,bit)-matrix,
a frequency basis change times the family of two-by-two blocks. The whole
matrix is `total`.

Main statement: `ThetaGate`.
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped Matrix MatrixGroups Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open scoped Matrix.Norms.Elementwise BigOperators
open Function.Periodic

/-- Pauli matrices with fourth-root phases. -/
def pauli : Set (Mat Bool) :=
  {B | ∃ (p q : Bool) (u : ℂ), u^4 = 1 ∧
    B = Matrix.of fun i j => if i = (p ^^ j) then u * sign (q && j) else 0}

def preservesPauli (B : Mat Bool) : Prop := ((fun A => B * A * Bᴴ) '' pauli) = pauli

def binary : Mat Bool :=
  Matrix.of fun i j => (sign (i && j) : ℂ) / Real.sqrt 2

def quarterPhase : Mat Bool :=
  Matrix.diagonal fun j => if j then Complex.I else 1

def turns (d : ℕ) : Set (Mat Bool) :=
  {A ∈ unitary (Mat Bool) | preservesPauli A ∧ A.det ^ d = 1}

def integerDistance (x : ℝ) : ℝ := infDist x (Set.range (fun i : ℤ => (i : ℝ)))

namespace Level

variable (l : Level)

structure Half where
  val : l.A → Plane ℝ
  double : ∀ p, p ≠ 0 → (2:ℝ) • val p - frac p ∈ range inc

def half : l.Half := ⟨fun p => (2:ℝ)⁻¹ • frac p, fun p _ => by
  rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul, sub_self]
  exact ⟨0, by ext; simp [inc]⟩⟩

abbrev Cloud := l.F → Mat l.Wire

def addA (v : Plane ℤ) : Equiv.Perm l.Wire :=
  Equiv.prodCongr (Equiv.addRight (red l.N v)) (Equiv.refl _)

def wave : Mat l.Wire :=
  Matrix.of fun i j =>
    if i.2 = j.2 then e (sign j.2 * bracket (digit i.1) (frac j.1) : ℝ) / l.N else 0

def frequency (v : Plane ℤ) (i : l.Wire) : ℂ :=
  e (-(sign i.2 * bracket (inc v) (frac i.1)) : ℝ)

def block (w : l.Half) (τ : ℍ) (v : Plane ℝ) (p : l.A) : Mat Bool :=
  if p = 0 then 1 else raw τ v (w.val p)

/-- Gate by fractional fiber (no scalar removed). -/
def gate (b : Frame) (w : l.Half) (τ : ℍ) : l.Cloud :=
  fun f => l.wave * ctrl (l.block w τ (l.coord b f))

/-- Total gate. -/
def total (b : Frame) (w : l.Half) (τ : ℍ) : Mat l.GridCoordinate := ctrl (l.gate b w τ)

/-- Input change-of-chart matrix, computed at i. Needs `refract γ b = b'`. -/
def input (b b' : Frame) (w : l.Half) (γ : SL(2,ℤ)) : Mat l.GridCoordinate :=
  (l.total b' w (γ • UpperHalfPlane.I))⁻¹ *
  perm (l.faceChange b b' γ) * l.total b w UpperHalfPlane.I

def order (b : Frame) (w : l.Half) (f : l.F) (p : l.A) (j : Bool) : ℝ :=
  if p = 0 then 0 else
    let x := l.coord b f true
    let y := w.val p true
    min (integerDistance (x + y + j.toNat / 2) ^ 2) (integerDistance (x - y + j.toNat / 2) ^ 2) -
    integerDistance (x + 1/2) ^ 2 + 1/24

/-- Common denominator for cusp expansions. -/
def den : ℕ := 24 * (12 * l.N * l.M)^2

def TrivialMonodromy (b : Frame) (w : l.Half) (γ : SL(2,ℤ)) : Prop :=
  l.outMon b γ = 1 ∧ l.input b b w γ = 1

end Level

namespace Level

/-- Change of coordinates for gate, around any cusp or on base. -/
structure Turn (l : Level) (b b' : Frame) (w : l.Half) (γ : SL(2,ℤ))
    extends l.Carry b b' γ where
  U : Mat l.Wire
  unitaryU : U ∈ unitary (Mat l.Wire)
  face_eq (τ f) :
    l.gate b' w (γ • τ) (e f) * U = perm (d f) * l.gate b w τ f
  total_eq (τ) :
    l.total b' w (γ • τ) * l.input b b' w γ =
      perm (l.faceChange b b' γ) * l.total b w τ
  separation : l.input b b' w γ =
    perm (Equiv.prodCongr e (Equiv.refl _)) * ctrl (fun _ => U)
  bit : l.A → Mat Bool
  bit_unitary (p) : bit p ∈ unitary (Mat Bool)
  bit_pauli (p) : preservesPauli (bit p)
  bit_det (p) : (bit p).det ^ l.den = 1
  chart_block (τ f p) :
    let p' := LPerm _ γ p
    l.block w (γ • τ) (l.coord b' (e f)) p' * bit p =
      Matrix.diagonal (fun σ => l.frequency (t f) (p',σ)) *
        l.block w τ (l.coord b f) p
  permute : U = perm (Equiv.prodCongr (LPerm _ γ) (Equiv.refl _)) * ctrl bit

/-- Rate data for welding energy argument at each cusp of the modular curve. -/
structure Rates (l : Level) where
  r : l.F → l.Wire → ℝ
  U : Mat l.Wire
  unitaryU : U ∈ unitary (Mat l.Wire)
  bound (f i) : |r f i| ≤ 100
  e : Equiv.Perm l.F
  lip (f g i) : |r (e f) i - r (e g) i| ≤
    100 * (‖digit f - digit g‖ / l.M)

def Rates.Charted {l : Level} (s : l.Rates) (b : Frame) (w : l.Half) (γ : SL(2,ℤ)) :
    Prop :=
  ∃ (b' : Frame) (T : l.Turn b' b w γ),
    refract γ b' = b ∧ s.U = T.U ∧ s.e = T.e ∧
    ∀ f p j, s.r (s.e f) (p,j) = 2 * Real.pi * l.order b' w f p j

end Level

/-- The theta gate: coordinate formulas, analytic and uniform bounds, finite
monodromy, and extension after removing column orders. -/
class Gates : Prop where
  den_pos (l : Level) : 0 < l.den
  wave (l : Level) : l.wave ∈ unitary (Mat l.Wire)
  frequency (l : Level) (v) : perm (l.addA v) * l.wave =
    l.wave * Matrix.diagonal (l.frequency v)
  signed (l : Level) :
    Function.Bijective (fun i : l.Wire => (if i.2 then -i.1 else i.1, i.2))
  shift (l : Level) (w τ v t p) : l.block w τ (v + inc t) p =
    Matrix.diagonal (fun σ => l.frequency (-t) (p,σ)) * l.block w τ v p
  change_half (l : Level) (w w' p) :
    ∃ u ∈ unitary (Mat Bool), preservesPauli u ∧ u.det ^ l.den = 1 ∧
      ∀ τ v, l.block w' τ v p = l.block w τ v p * u
  binary_rule (τ v w) :
    raw (ModularGroup.S • τ) (LPerm ℝ ModularGroup.S v) (LPerm ℝ ModularGroup.S w) =
    -(raw τ v w * binary)
  chirp_rule (τ v w) :
    raw (ModularGroup.T • τ) (LPerm ℝ ModularGroup.T v) (LPerm ℝ ModularGroup.T w) =
    e (-5/24) • (raw τ v w * quarterPhase)
  pauli_finite : pauli.Finite
  pauli_group : 1 ∈ pauli ∧
    ∀ A ∈ pauli, A ∈ unitary (Mat Bool) ∧ (Aᴴ ∈ pauli) ∧ ∀ B ∈ pauli, A * B ∈ pauli
  pauli_comm (B : Mat Bool) (h : ∀ A ∈ pauli, A * B = B * A) : ∃ c : ℂ, B = c • 1
  turns_group (d) : 1 ∈ turns d ∧
    ∀ A ∈ turns d, (Aᴴ ∈ turns d) ∧ ∀ B ∈ turns d, A * B ∈ turns d
  turns_basic (l : Level) :
    binary ∈ turns l.den ∧ quarterPhase ∈ turns l.den ∧ pauli ⊆ turns l.den
  turns_finite {d : ℕ} (hd : d ≠ 0) : (turns d).Finite

  odd_grid (l : Level) (b f τ) : oddNorm τ (l.coord b f) ≠ 0
  theta_double (l : Level) (b f τ w) {p : l.A} (hp : p ≠ 0) :
    theta τ (2 * Z τ (l.coord b f)) ≠ 0 ∧
    theta τ (2 * Z τ ((w : l.Half).val p)) ≠ 0
  unit (l : Level) (b w τ) : IsUnit (l.gate b w τ)
  holo (l : Level) (b w τ) :
    DifferentiableAt ℂ (l.gate b w ∘ UpperHalfPlane.ofComplex) ((τ:ℍ):ℂ)
  unit_total (l : Level) (b w τ) : IsUnit (l.total b w τ)
  holo_total (l : Level) (b w τ) :
    DifferentiableAt ℂ (l.total b w ∘ UpperHalfPlane.ofComplex) ((τ:ℍ):ℂ)
  turn (l : Level) (b b' w γ) (h : refract γ b = b') :
    Nonempty (l.Turn b b' w γ)
  input_one (l : Level) (b w) : l.input b b w 1 = 1
  input_mul (l : Level) (b b' b'' w γ δ)
      (hγ : refract γ b' = b'') (hδ : refract δ b = b') :
    l.input b b'' w (γ * δ) = l.input b' b'' w γ * l.input b b' w δ
  finite (l : Level) (b b' w) :
    Set.Finite (l.input b b' w '' {γ | refract γ b = b'})
  dark (l : Level) (b w) :
    ∃ S : Subgroup (CongruenceSubgroup.Gamma 3), S.FiniteIndex ∧ S.Normal ∧
      ∀ γ ∈ S, l.TrivialMonodromy b w γ.1
  const_dark (l : Level) (b w) (γ : CongruenceSubgroup.Gamma 3)
      (h : l.TrivialMonodromy b w γ.1) (τ) : l.gate b w (γ.1 • τ) = l.gate b w τ

  compact (K : Set ℍ) (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ K, ∀ (γ : SL(2,ℤ)) (l : Level) (b w),
      Tab (l.gate b w (γ • τ)) C ∧ Bill (l.total b w (γ • τ)) C
  logs (K : Set ℍ) (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, ∀ τ ∈ K, ∀ (l : Level) (b w),
      ∃ r : l.F → l.A → Bool → ℝ,
        (∀ f p, Receipt (l.block w τ (l.coord b f) p) (r f p)) ∧
        (𝔼 f, 𝔼 p, 𝔼 j, |r f p j| ^ n) ≤ C
  order_rat (l : Level) (b w f p j) : ∃ k : ℤ, l.order b w f p j * l.den = k
  order_bound (l : Level) (b w f p j) : |l.order b w f p j| ≤ 1
  order_lip (l : Level) (b w f g p j) (v : Plane ℤ) :
    |l.order b w f p j - l.order b w g p j| ≤
      2 * dist (l.coord b f) (l.coord b g + inc v)
  cusp (l : Level) (b w f p)
      (d : ℕ) (hd : 0 < d) (hden : l.den ∣ d) :
    ∃ u : ℂ → Mat Bool, DifferentiableOn ℂ u (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, IsUnit (u z)) ∧
      ∀ τ : ℍ, u (qParam d τ) =
        l.block w τ (l.coord b f) p *
        Matrix.diagonal (fun j => e (-(τ:ℂ) * l.order b w f p j))

  order_rates (l : Level) (b w) :
    ∃ s : l.Rates, s.U = 1 ∧ s.e = 1 ∧
      ∀ f p j, s.r f (p,j) = 2 * Real.pi * l.order b w f p j
  tail (l : Level) (b w) (γ : SL(2,ℤ))
      (d : ℕ) (hd : 0 < d) (hden : l.den ∣ d) (H : ℝ) :
    ∃ (s : l.Rates) (u : ℂ → l.Cloud), s.Charted b w γ ∧
      DifferentiableOn ℂ u (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, IsUnit (u z)) ∧
      ∀ τ : ℍ, u (qParam d τ) =
        l.gate b w (γ • τ) * fun f => s.U *
          Matrix.diagonal (fun i => Complex.exp ((-(τ:ℂ) * Complex.I - H) * s.r f i))

/-- *Arithmetic estimates* Lemma F.17, with theta formulas. Applies also to *p-adic Schanuel* Appendix. -/
def ThetaGate : Prop := Grids ∧ Jacobi ∧ Gates

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
