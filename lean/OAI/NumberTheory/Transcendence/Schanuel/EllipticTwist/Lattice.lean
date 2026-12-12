module

public import Mathlib.NumberTheory.Modular
public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Analysis.Matrix.Normed

/-! # Elliptic lattice coordinates and twisting assertions

For elliptic part of activation (Schanuel).
Axes in order τ,1. Label x is real coordinate **pair** for the
variable z=arg τ x on ℂ; frequency p also a real pair. Throughout
move them both by inverse transpose when acting on τ by SL₂.
Examples of interest may have z mod lattice small; lattice guard
is automatic for bounded levels in tall charts (Off.guard).

Target Gate: matrix f(z) for each τ,p meromorphic on the elliptic
curve, twisting by a character in each row (paper F9; det=1;
here do not require any coherence as p varies). Singularities
**only at lattice**, pole order ≤2. Modular covariance exact with
p in the universal cover not taken modulo ℤ². `Peel` certificate
of how tame the pole is near z=0: z² f(z) equals finite word
in constant unitary matrices and diag(z,1), times analytic
SL₂ matrix (write as a left factor independent of z times a
perturbation of identity vanishing at z=0).

Phase trick e.g. p a dual grid vector shifted by fixed thirds
(real label coordinates mod levels transported with it).
Quantitative bounds require frequency avoiding half-points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist

open UpperHalfPlane Filter
open scoped Topology

open scoped Matrix MatrixGroups

abbrev Row := Fin 2 → ℝ
abbrev IntRow := Fin 2 → ℤ
abbrev Block := Matrix (Fin 2) (Fin 2) ℂ

def arg (τ : ℍ) (p : Row) : ℂ := p 0 * (τ : ℂ) + p 1

def inc (n : IntRow) : Row := fun i => n i

def lat (τ : ℍ) (n : IntRow) : ℂ := arg τ (inc n)

def Potential : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ z : ℂ, ∀ δ : ℝ, 0 < δ → (∀ n, δ ≤ dist z (lat τ n)) →
        f z ≠ 0 ∧
          |Real.log ‖f z‖ - Real.pi * z.im ^ 2 / τ.im| ≤ C * τ.im + |Real.log δ|

def phase (n : IntRow) (p : Row) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((p 0 : ℂ) * n 1 - (p 1 : ℂ) * n 0))

def phased (n : IntRow) (p : Row) : Block :=
  !![phase n p, 0; 0, phase n (-p)]

def move (γ : SL(2, ℤ)) (p : Row) : Row :=
  (γ⁻¹).val.transpose.map (Int.cast (R := ℝ)) *ᵥ p

def Off (p : Row) : Prop := ∀ n, p ≠ inc n

def Away (τ : ℍ) (z : ℂ) : Prop := ∀ n, z ≠ lat τ n

def Guard (τ : ℍ) (h : ℝ) (z : ℂ) : Prop :=
  ∀ n, Real.exp (-h) ≤ dist z (lat τ n)

def Valid (p : Row) : Prop := Off (p + p)

def layer (z : ℂ) : Block := !![z,0; 0,1]

open scoped Matrix.Norms.Elementwise

structure Peel (f : ℂ → Block) (M : ℝ) where
  g : ℂ → Block
  u : Fin 4 → Block
  unitary : ∀ i, u i ∈ unitary Block
  special : ∀ i, (u i).det = 1
  hol : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ∀ a b, DifferentiableAt ℂ (fun w => (g w) a b) z
  det : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → (g z).det = 1
  bound : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ‖g z‖ ≤ M
  eqn : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 →
    z ^ 2 • f z =
      g z * layer z * u 0 * layer z * u 1 * layer z * u 2 * layer z * u 3

def coord (τ : ℍ) (p z : Row) (f : ℍ → Row → ℂ → Block) : Block :=
  f τ p (arg τ z)

structure Gate where
  G : ℍ → Row → ℂ → Block
  C : ℝ
  pos : 0 < C
  det (τ : ℍ) (p : Row) (z : ℂ) : Valid p → Away τ z → (G τ p z).det = 1
  lattice (τ : ℍ) (p : Row) (z : ℂ) (n : IntRow) :
    Valid p → Away τ z →
      G τ p (z + lat τ n) = phased n p * G τ p z
  transform (γ : SL(2, ℤ)) (τ : ℍ) (p x : Row) :
    Valid p → Off x → coord (γ • τ) (move γ p) (move γ x) G = coord τ p x G
  hol (τ : ℍ) (p : Row) (z : ℂ) : Valid p → Away τ z →
    ∀ a b, DifferentiableAt ℂ (fun w => (G τ p w) a b) z
  holBase (p x : Row) : Valid p → Off x → ∀ τ : ℍ, ∀ a b,
    DifferentiableAt ℂ (fun t => (coord (ofComplex t) p x G) a b) (τ : ℂ)
  bound (τ : ℍ) (Y : 1 / 2 ≤ τ.im) (p : Row) (h : ℝ) (z : ℂ) :
    0 ≤ h → Guard τ h (arg τ (p+p)) → Guard τ h z →
      ‖G τ p z‖ ≤ Real.exp (C * (τ.im + h))
  peel (τ : ℍ) (Y : 1 / 2 ≤ τ.im) (p : Row) (h : ℝ) :
    0 ≤ h → Guard τ h (arg τ (p+p)) → Peel (G τ p) (Real.exp (C * (τ.im + h)))

def HasTwist : Prop := Nonempty Gate

@[simp] lemma arg_zero (τ : ℍ) : arg τ 0 = 0 := by simp [arg]

lemma arg_add (τ : ℍ) (p q : Row) : arg τ (p + q) = arg τ p + arg τ q := by
  simp [arg]
  ring

lemma arg_neg (τ : ℍ) (p : Row) : arg τ (-p) = -arg τ p := by
  simp [arg]; ring

@[simp] lemma inc_zero : inc 0 = 0 := by ext; simp [inc]

lemma inc_add (m n : IntRow) : inc (m+n) = inc m + inc n := by ext; simp [inc]

lemma inc_neg (m : IntRow) : inc (-m) = -inc m := by ext; simp [inc]

@[simp] lemma lat_zero (τ : ℍ) : lat τ 0 = 0 := by simp [lat]

lemma lat_add (τ : ℍ) (m n : IntRow) : lat τ (m+n) = lat τ m + lat τ n := by
  simp [lat, inc_add, arg_add]

lemma lat_neg (τ : ℍ) (m : IntRow) : lat τ (-m) = -lat τ m := by
  simp [lat, inc_neg, arg_neg]

lemma arg_injective (τ : ℍ) : Function.Injective (arg τ) := by
  intro p q h
  have t := congrArg Complex.im h
  simp [arg, τ.im_ne_zero] at t
  simp [arg, t] at h
  ext i
  fin_cases i <;> assumption

lemma away_iff (τ : ℍ) (p : Row) : Away τ (arg τ p) ↔ Off p := by
  simp [Away, lat, (arg_injective τ).eq_iff, Off]

lemma Guard.away {τ : ℍ} {h} {z} (hg : Guard τ h z) : Away τ z := fun n =>
  dist_pos.mp ((Real.exp_pos _).trans_le (hg n))

lemma Valid.off {p} (hp : Valid p) : Off p := by
  intro n e
  exact hp (n+n) (by rw [e, inc_add])

def shift (γ : SL(2, ℤ)) (n : IntRow) : IntRow := (γ⁻¹).val.transpose *ᵥ n

lemma move_inc (γ : SL(2, ℤ)) (n : IntRow) : move γ (inc n) = inc (shift γ n) := by
  ext
  simp [move, inc, shift, Matrix.mulVec, dotProduct]

lemma move_one (p) : move 1 p = p := by simp [move]

lemma move_mul (γ δ) (p) : move (γ * δ) p = move γ (move δ p) := by
  simp [move, Matrix.transpose_mul, Matrix.mulVec_mulVec]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

lemma move_add (γ) (p q) : move γ (p + q) = move γ p + move γ q := by
  simp [move, Matrix.mulVec_add]

lemma move_neg (γ) (p) : move γ (-p) = -move γ p := by simp [move, Matrix.mulVec_neg]

lemma Off.move' {p} (hp : Off p) (γ) : Off (move γ p) := by
  intro n e
  apply hp (shift γ⁻¹ n)
  rw [← move_inc, ← e, ← move_mul, inv_mul_cancel, move_one]

lemma Valid.move' {p} (hp : Valid p) (γ) : Valid (move γ p) := by
  unfold Valid
  rw [← move_add]
  exact Off.move' hp γ

lemma arg_nsmul (τ : ℍ) (p : Row) (n : ℕ) :
    arg τ (n • p) = (n : ℂ) * arg τ p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, arg_add, ih]
    push_cast
    ring

lemma inc_nsmul (x : IntRow) (n : ℕ) : inc (n • x) = n • inc x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, inc_add, ih]

lemma lat_nsmul (τ : ℍ) (x : IntRow) (n : ℕ) :
    lat τ (n • x) = (n : ℂ) * lat τ x := by
  rw [lat, inc_nsmul, arg_nsmul]; rfl

lemma norm_lat {τ : ℍ} (Y : 1 / 2 ≤ τ.im) {x : IntRow} (hx : x ≠ 0) :
    1 / 2 ≤ ‖lat τ x‖ := by
  by_cases h : x 0 = 0
  · have : x 1 ≠ 0 := fun e => hx <| by ext i; fin_cases i <;> assumption
    simp [lat, arg, inc, h]
    have : (1 : ℝ) ≤ |(x 1 : ℝ)| := by exact_mod_cast Int.one_le_abs this
    linarith
  · apply le_trans _ (Complex.abs_im_le_norm _)
    simp [lat, arg, inc, abs_mul, abs_of_pos τ.im_pos]
    have : (1 : ℝ) ≤ |(x 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h
    simpa using Y.trans (le_mul_of_one_le_left τ.im_pos.le this)

def Level (d : ℕ) (p : Row) : Prop := ∃ n, d • p = inc n

lemma Level.move' {d} {p} (hp : Level d p) (γ) : Level d (move γ p) := by
  rcases hp with ⟨n,rfl'⟩
  refine ⟨shift γ n, ?_⟩
  rw [← move_inc, ← rfl']
  simp only [move, Matrix.mulVec_smul]

lemma Off.guard {τ : ℍ} (Y : 1 / 2 ≤ τ.im) {p} (hp : Off p) {d : ℕ}
    (lev : Level d p) (hd : 0 < d) {h : ℝ} (dh : 2 * d ≤ Real.exp h) :
    Guard τ h (arg τ p) := by
  intro n
  rw [Real.exp_neg, ← one_div, dist_eq_norm]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  rcases lev with ⟨m,e⟩
  have f : lat τ (m + -(d • n)) = d * (arg τ p - lat τ n) := by
    rw [lat_add, lat_neg, lat_nsmul, lat, ← e, arg_nsmul]; ring
  have a := (away_iff τ p).mpr hp n
  have c : lat τ (m + -(d • n)) ≠ 0 := by
    rw [f]; exact mul_ne_zero (by exact_mod_cast hd.ne') (sub_ne_zero.mpr a)
  have b := norm_lat (x := m + -(d • n)) Y (fun he => c (by rw [he, lat_zero]))
  rw [f, norm_mul, Complex.norm_natCast] at b
  nlinarith [norm_nonneg (arg τ p - lat τ n)]
