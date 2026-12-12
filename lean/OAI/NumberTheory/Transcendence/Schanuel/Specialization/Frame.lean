module

public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Frames for mixed Tate filtrations

The columns of degree at most `n` span the filtration step of index `-n`. Griffiths
transversality allows differentiation to raise the degree by at most one.

The dormant frame splits the weights, with degree `w` corresponding to Tate weight `-2w`. In
these coordinates a map preserves both the weights and the dormant filtration precisely when
it has degree zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Matrix

/-- Weight-preserving (weight degree is nondecreasing). -/
abbrev PreservesWeights {ι κ R : Type*} [Zero R]
    (s : ι → ℕ) (t : κ → ℕ) (M : Matrix κ ι R) : Prop :=
  ShiftGE (fun i => (t i : ℤ)) (fun i => (s i : ℤ)) 0 M

/-- Flag-preserving in split coordinates (degree is nonincreasing). -/
abbrev PreservesFlag {ι κ R : Type*} [Zero R]
    (s : ι → ℕ) (t : κ → ℕ) (M : Matrix κ ι R) : Prop :=
  ShiftGE (fun i => -(t i : ℤ)) (fun i => -(s i : ℤ)) 0 M

/-- Pure in split coordinates (homogeneous of shift zero). -/
abbrev PreservesDegree {ι κ R : Type*} [Zero R]
    (s : ι → ℕ) (t : κ → ℕ) (M : Matrix κ ι R) : Prop :=
  ShiftHomog (fun i => (t i : ℤ)) (fun i => (s i : ℤ)) 0 M

/-- A flag frame. -/
@[ext]
structure Frame (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R] where
  degree : ι → ℕ
  basis : GL ι R

variable {ι κ σ R S : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype σ] [DecidableEq σ] [CommRing R] [CommRing S]

namespace Frame

/-- Forward (frame → ambient). -/
abbrev mat (F : Frame ι R) := F.basis.val
/-- Backward (ambient → frame), i.e. coordinates. -/
abbrev coor (F : Frame ι R) := (F.basis⁻¹).val

/-- Splits weights if the degrees are weights. -/
abbrev SplitsWeights (F : Frame ι R) : Prop := PreservesWeights F.degree F.degree F.mat

lemma SplitsWeights.coor {F : Frame ι R} (h : F.SplitsWeights) : PreservesWeights F.degree F.degree F.coor :=
  h.inv

lemma mat_mul_coor (F : Frame ι R) : F.mat * F.coor = 1 := Units.mul_inv _
lemma coor_mul_mat (F : Frame ι R) : F.coor * F.mat = 1 := Units.inv_mul _

/-- Transport of a frame. -/
def map (f : R →+* S) (F : Frame ι R) : Frame ι S :=
  ⟨F.degree, GeneralLinearGroup.map f F.basis⟩

lemma mat_map (f : R →+* S) (F : Frame ι R) :
    (F.map f).mat = F.mat.map f := rfl

lemma coor_map (f : R →+* S) (F : Frame ι R) :
    (F.map f).coor = F.coor.map f := rfl

/-- Change to the frame coordinates of a map in ambient coordinates. -/
def Twist (F : Frame ι R) (G : Frame κ R) (M : Matrix κ ι R) : Matrix κ ι R :=
  G.coor * M * F.mat

lemma twist_one (F : Frame ι R) : Twist F F 1 = 1 := by
  rw [Twist, Matrix.mul_one, coor_mul_mat]

lemma twist_mul (F : Frame ι R) (G : Frame κ R) (H : Frame σ R)
    (M : Matrix σ κ R) (N : Matrix κ ι R) :
    Twist F H (M * N) = Twist G H M * Twist F G N := by
  unfold Twist
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc G.mat, mat_mul_coor, Matrix.one_mul]

lemma untwist (F : Frame ι R) (G : Frame κ R) (M : Matrix κ ι R) :
    G.mat * Twist F G M * F.coor = M := by
  rw [Twist, ← Matrix.mul_assoc, ← Matrix.mul_assoc G.mat,
    mat_mul_coor, Matrix.one_mul, Matrix.mul_assoc, mat_mul_coor, Matrix.mul_one]

lemma twist_untwist (F : Frame ι R) (G : Frame κ R) (M : Matrix κ ι R) :
    Twist F G (G.mat * M * F.coor) = M := by
  rw [Twist, ← Matrix.mul_assoc, ← Matrix.mul_assoc G.coor,
    coor_mul_mat, Matrix.one_mul, Matrix.mul_assoc, coor_mul_mat, Matrix.mul_one]

lemma map_twist (f : R →+* S) (F : Frame ι R) (G : Frame κ R) (M : Matrix κ ι R) :
    (Twist F G M).map f =
      Twist (F.map f) (G.map f) (M.map f) := by
  rw [Twist, Twist, Matrix.map_mul, Matrix.map_mul, mat_map, coor_map]

/-- Flag-arrow condition. -/
abbrev Arrow (F : Frame ι R) (G : Frame κ R) (M : Matrix κ ι R) : Prop :=
  PreservesFlag F.degree G.degree (Twist F G M)

/-- Strict quotient condition: compatible, with a section compatible
with the flags. -/
def Surj (F : Frame ι R) (G : Frame κ R) (M : Matrix κ ι R) : Prop :=
  Arrow F G M ∧ ∃ P, Arrow G F P ∧ M * P = 1

/-- Strict subobject condition: compatible, with a retraction compatible
with the flags. -/
def Inj (F : Frame ι R) (G : Frame κ R) (M : Matrix κ ι R) : Prop :=
  Arrow F G M ∧ ∃ P, Arrow G F P ∧ P * M = 1

/-- Compatibility used on dormant splittings. -/
abbrev Central (F : Frame ι R) (G : Frame κ R) (M : Matrix κ ι R) : Prop :=
  PreservesDegree F.degree G.degree (Twist F G M)

/-- Membership in the step of index `-n`. -/
def Mem (F : Frame ι R) (n : ℕ) (v : ι → R) : Prop :=
  ∀ i, n < F.degree i → (F.coor *ᵥ v) i = 0

end Frame

/-- A family of frames, with fixed degrees (properties of the
family are demanded only locally at zero). -/
structure Arc (ι : Type*) [Fintype ι] [DecidableEq ι] where
  degree : ι → ℕ
  basis : ℂ → GL ι ℂ

namespace Arc

open Filter Topology
open scoped Matrix.Norms.Operator

def atPt (A : Arc ι) (z : ℂ) : Frame ι ℂ := ⟨A.degree, A.basis z⟩

abbrev mat (A : Arc ι) (z : ℂ) := (A.atPt z).mat
abbrev coor (A : Arc ι) (z : ℂ) := (A.atPt z).coor

def Hol (A : Arc ι) : Prop :=
  AnalyticAt ℂ A.mat 0

/-- Holomorphic across zero and satisfies transversality. -/
def Transverse (A : Arc ι) : Prop :=
  A.Hol ∧ ∀ᶠ z in 𝓝 (0 : ℂ),
    ShiftGE (fun i => -(A.degree i : ℤ)) (fun i => -(A.degree i : ℤ)) (-1)
      (A.coor z * deriv A.mat z)

/-- Strict surjection in a punctured neighborhood, with tame lifts. -/
def Surj (A : Arc ι) (B : Arc κ) (M : Matrix κ ι ℂ) : Prop :=
  ∃ N : ℕ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), Frame.Arrow (A.atPt z) (B.atPt z) M ∧
    ∃ P, Frame.Arrow (B.atPt z) (A.atPt z) P ∧
      M * P = 1 ∧ ‖P‖ ≤ (‖z‖ ^ N)⁻¹

/-- Strict injection in a punctured neighborhood, with tame retractions. -/
def Inj (A : Arc ι) (B : Arc κ) (M : Matrix κ ι ℂ) : Prop :=
  ∃ N : ℕ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), Frame.Arrow (A.atPt z) (B.atPt z) M ∧
    ∃ P, Frame.Arrow (B.atPt z) (A.atPt z) P ∧
      P * M = 1 ∧ ‖P‖ ≤ (‖z‖ ^ N)⁻¹

end Arc

end OAI.NumberTheory.Transcendence.Schanuel.Specialization
