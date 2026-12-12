module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Jets
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
public import OAI.Analysis.Harmonic.Disc

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)

/-- Scalar disk automorphism (or constant), routing to the unit circle. -/
def sandwich (z : ℂ) : ℂ → ℂ :=
  if ‖z‖ < 1 then discSwap z else fun _ => z

lemma sandwich_zero (z : ℂ) : sandwich z 0 = z := by unfold sandwich; split <;> simp

lemma sandwich_analytic (z : ℂ) : AnalyticOnNhd ℂ (sandwich z) (closedBall 0 1) := by
  unfold sandwich
  split
  next h => exact discSwap.analytic (mem_ball_zero_iff.mpr h)
  · exact analyticOnNhd_const

lemma sandwich_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖sandwich z w‖ ≤ 1 := by
  unfold sandwich
  split
  next h =>
    rw [← mem_closedBall_zero_iff] at hw ⊢
    exact discSwap.maps_closedBall (mem_ball_zero_iff.mpr h) hw
  · exact hz

lemma sandwich_norm {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ = 1) : ‖sandwich z w‖ = 1 := by
  unfold sandwich
  split
  next h =>
    rw [← mem_sphere_zero_iff_norm] at hw ⊢
    exact discSwap.maps_sphere (mem_ball_zero_iff.mpr h) hw
  next h => exact hz.antisymm (not_lt.mp h)

abbrev ModeRow (Z : Type) (D : ℕ) := Matrix Z (Fin D × Z) ℂ
abbrev ModeMat (Z : Type) (D : ℕ) := Matrix (Fin D × Z) (Fin D × Z) ℂ

/-- Subspace of allowed individual blocks.
`band` (unrelated to digit bands) is used to control leakage at anchors.
Examples: `⊤` or a span of permutations. -/
abbrev Band (Z : Type) := Submodule ℂ (Matrix Z Z ℂ)

section Blocks
variable {Z m n : Type}

def InRow (B : Band Z) (A : Matrix Z (m × Z) ℂ) : Prop :=
  ∀ j : m, A.submatrix id (Prod.mk j) ∈ B

def InBand (B : Band Z) (A : Matrix (m × Z) (n × Z) ℂ) : Prop :=
  ∀ (i : m) (j : n), A.submatrix (Prod.mk i) (Prod.mk j) ∈ B

variable {B : Band Z} {A A' : Matrix Z (m × Z) ℂ}

lemma InRow.sub (h : InRow B A) (h' : InRow B A') : InRow B (A - A') :=
  fun j => B.sub_mem (h j) (h' j)

lemma InRow.smul (h : InRow B A) (c : ℂ) : InRow B (c • A) :=
  fun j => B.smul_mem _ (h j)

lemma inBand_rows {A : m → Matrix Z (n × Z) ℂ} (h : ∀ i, InRow B (A i)) :
    InBand B (rows A) := fun i j => h i j

lemma InBand.sub {A A' : Matrix (m × Z) (n × Z) ℂ}
    (h : InBand B A) (h' : InBand B A') : InBand B (A - A') :=
  fun i j => B.sub_mem (h i j) (h' i j)

lemma InBand.smul {A : Matrix (m × Z) (n × Z) ℂ}
    (h : InBand B A) (c : ℂ) : InBand B (c • A) :=
  fun i j => B.smul_mem _ (h i j)

variable [DecidableEq Z]

/-- Scalar mode row, tensored with identity. -/
def ribbon (Z : Type) [DecidableEq Z] (c : m → ℂ) : Matrix Z (m × Z) ℂ :=
  Matrix.of fun a b => c b.1 * (1 : Matrix Z Z ℂ) a b.2

lemma ribbon_submatrix (c : m → ℂ) (j : m) :
    (ribbon Z c).submatrix id (Prod.mk j) = c j • (1 : Matrix Z Z ℂ) := rfl

lemma inRow_ribbon (h : 1 ∈ B) (c : m → ℂ) : InRow B (ribbon Z c) :=
  fun j => B.smul_mem (c j) h

lemma rows_ribbon (c : n → m → ℂ) :
    rows (fun i => ribbon Z (c i)) = Matrix.of c ⊗ₖ 1 := rfl

lemma smul_ribbon (c : m → ℂ) (r : ℂ) :
    r • ribbon Z c = ribbon Z (fun j => r * c j) := by
  ext
  simp [ribbon, mul_assoc]

lemma norm_ribbon [Fintype Z] [Fintype m] [DecidableEq m]
    {C : ℝ} (hC : 0 ≤ C) {c : m → ℂ} (hc : ∀ j, ‖c j‖ ≤ C) :
    ‖ribbon Z c‖ ≤ Real.sqrt (Fintype.card m) * C := by
  rw [← l2_opNorm_conjTranspose]
  change ‖rows (fun j => (c j • (1 : Matrix Z Z ℂ))ᴴ)‖ ≤ _
  refine norm_rows hC fun j => ?_
  rw [l2_opNorm_conjTranspose, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) l2_opNorm_one_le).trans (hc j)

end Blocks

variable {ι : Type} {w : ThermalScale ι}

/-- Register indexing the simultaneous samples. -/
abbrev mode (w : ThermalScale ι) (D : ι → ℕ) [∀ i, NeZero (D i)] : ThermalReg w :=
  ThermalReg.mkOf w (fun i => Fin (D i))

/-- Boundary data specification for a return disk (not just harmonic measures). -/
structure Mask (V : ThermalReg w) where
  /-- Good open portion of the circle on which the boundary is controlled. -/
  good : Set Circle
  /-- Label transform at good boundary points. -/
  perm : Circle → ∀ i, Equiv.Perm (V i)
  /-- Locally constant on good. -/
  locally_eq : ∀ p ∈ good, ∀ᶠ q in 𝓝 p, q ∈ good ∧ perm q = perm p
  finite : (perm '' good).Finite

lemma Mask.isOpen_good {V : ThermalReg w} (m : Mask V) : IsOpen m.good :=
  isOpen_iff_mem_nhds.mpr fun p hp => (m.locally_eq p hp).mono fun _ h => h.1

section Disk
variable {Z : Type} [Fintype Z] [DecidableEq Z] {d : ℕ}

/-- Analytic row with operator norm at most one on the unit disk. -/
structure Calm (g : ℂ → ModeRow Z d) : Prop where
  analytic : AnalyticOnNhd ℂ g (closedBall 0 1)
  norm_le : ∀ z, ‖z‖ ≤ 1 → ‖g z‖ ≤ 1
end Disk

/-- Return witness `h` through a sample on the outer ring
(`false` = X-source g, `true` = Y-target F), at one cloud index. -/
structure Return {V : ThermalReg w} {d : ℕ} (i : ι) (B : Band (V i)) (H : ℝ)
    (g F : ℂ → ModeRow (V i) d)
    (side : Bool) (z : ℂ) (m : Mask V) (h : ℂ → ModeRow (V i) d) : Prop where
  calm : Calm h
  /-- At X we are allowed a scalar-row correction. -/
  source : side = false → ∃ c : Fin d → ℂ, (∀ j, ‖c j‖ ≤ 1) ∧
    h 0 = g z + ribbon (V i) c
  /-- At Y we are allowed a contraction. -/
  target : side = true → ∃ a : ℂ, ‖a‖ ≤ 1 ∧ F z = a • h 0
  band : ∀ t : Circle, InRow B (h t)
  /-- On the good portion the row lands back in the inner X disk. -/
  good : ∀ t ∈ m.good, ∃ (u : ℂ) (c : Fin d → ℂ), ‖u‖ ≤ exp (-H) ∧
    (∀ j, ‖c j‖ ≤ 1) ∧ h t = (m.perm t i).pmat ℂ * (g u + ribbon (V i) c)

/-- One cloud index. -/
structure Sheet (V : ThermalReg w) (i : ι) (d : ℕ) (B : Band (V i)) (η H : ℝ)
    (menu : Bool → Finset (Mask V)) (target : ModeMat (V i) d)
    (g F : ℂ → ModeRow (V i) d) : Prop where
  source_calm : Calm g
  target_calm : Calm F
  band : ∀ z, ‖z‖ ≤ 1 → InRow B (g z)
  returns : ∀ side z, ‖z‖ = 1 → ∃ m ∈ menu side, ∃ h, Return i B H g F side z m h
  target_jet : ∃ c : Fin d → ℂ, (∀ j, ‖c j‖ ≤ exp (10000 * η / w.temp i)) ∧
    target = (diagonal c ⊗ₖ 1) * jet d F

/-- Analytic input. A *single finite menu* suffices for every point of
each outer ring at almost every index. State/metric tests are separate. -/
structure AnalyticData (V : ThermalReg w) (D : ι → ℕ) (band : ∀ i, Band (V i)) (η H : ℝ)
    (menu : Bool → Finset (Mask V)) (target : ∀ i, ModeMat (V i) (D i)) where
  /-- X-source. In the meromorphic model, essentially the regular part. -/
  g : ∀ i, ℂ → ModeRow (V i) (D i)
  /-- Y-target giving jet. -/
  F : ∀ i, ℂ → ModeRow (V i) (D i)
  spec : ∀ᶠ i in w.U, Sheet V i (D i) (band i) η H menu (target i) (g i) (F i)

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
