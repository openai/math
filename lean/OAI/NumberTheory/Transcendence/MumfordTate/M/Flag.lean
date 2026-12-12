module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.Shared.MatrixBlocks

/-!
# Flag-preserving matrices for measurements (§M)

The input space of proper cohomology has coordinates `U ⊕ F ⊕ T`, columns.
We keep a quotient with coordinates `F ⊕ T`. Its `T`-subspace is the dual
of the measured space. Thus the extension for the measurement is obtained
from this quotient by dualizing.

`IsFlag` says a matrix preserves this two-step flag, and `IsGood` adds
compatibility with a pairing on `F` and a specific map on `T`.
The diagonal blocks are also bundled in GL for flag-preserving invertible
matrices. `IsFlag.extGL` dualizes to get the induced action on the extension.
No assumptions of symmetry on pairings, etc.; these predicates are also
useful as closed conditions, with and without invertibility.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Matrix
open Groups

variable {U F T R S : Type*}

/-- The F-block. -/
def fblock (A : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R) : Matrix F F R :=
  A.toBlocks₂₂.toBlocks₁₁

/-- The T-block (action on dual of measured space). -/
def tblock (A : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R) : Matrix T T R :=
  A.toBlocks₂₂.toBlocks₂₂

/-- The U ≤ U ⊕ T flag is stable. -/
structure IsFlag [Zero R] (A : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R) : Prop where
  u : A.toBlocks₂₁ = 0
  t : A.toBlocks₂₂.toBlocks₁₂ = 0

/-- Flag condition plus pairing compatibility from `b` to `b'`
with multiplier `s`, and prescribed map `t` on dual of measured space. -/
structure IsGood [CommRing R] [Fintype F]
    (A : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R) (b b' : Matrix F F R) (s : R)
    (t : Matrix T T R) : Prop where
  flag : IsFlag A
  pair : (fblock A)ᵀ * b' * fblock A = s • b
  t_eq : tblock A = t

section

variable (A : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R)

theorem fblock_map (φ : R → S) : fblock (A.map φ) = (fblock A).map φ := rfl
theorem tblock_map (φ : R → S) : tblock (A.map φ) = (tblock A).map φ := rfl

variable [Zero R] [One R] [DecidableEq U] [DecidableEq F] [DecidableEq T]

theorem fblock_one : fblock (1 : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R) = 1 := by
  rw [fblock, toBlocks₂₂_one, toBlocks₁₁_one]

theorem tblock_one : tblock (1 : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R) = 1 := by
  rw [tblock, toBlocks₂₂_one, toBlocks₂₂_one]

theorem IsFlag.one : IsFlag (1 : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R) :=
  ⟨toBlocks₂₁_one, by rw [toBlocks₂₂_one, toBlocks₁₂_one]⟩

end

variable [CommRing R] [CommRing S]

section map

variable {A : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R}

theorem IsFlag.map (h : IsFlag A) (φ : R →+* S) : IsFlag (A.map φ) :=
  ⟨by rw [toBlocks₂₁_map, h.u, Matrix.map_zero _ (map_zero φ)],
   by rw [toBlocks₂₂_map, toBlocks₁₂_map, h.t, Matrix.map_zero _ (map_zero φ)]⟩

variable [Fintype F] {b b' : Matrix F F R} {s : R} {t : Matrix T T R}

theorem map_pair_lhs (φ : R →+* S) (A : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R)
    (b' : Matrix F F R) :
    ((fblock A)ᵀ * b' * fblock A).map φ =
      (fblock (A.map φ))ᵀ * b'.map φ * fblock (A.map φ) := by
  rw [Matrix.map_mul, Matrix.map_mul]; rfl

omit [Fintype F] in
theorem map_pair_rhs (φ : R →+* S) (s : R) (b : Matrix F F R) :
    (s • b).map φ = φ s • b.map φ :=
  Matrix.ext fun i j => map_mul φ s (b i j)

theorem IsGood.map (h : IsGood A b b' s t) (φ : R →+* S) :
    IsGood (A.map φ) (b.map φ) (b'.map φ) (φ s) (t.map φ) where
  flag := h.flag.map φ
  pair := by rw [← map_pair_lhs, h.pair, map_pair_rhs]
  t_eq := by rw [tblock_map, h.t_eq]

section sep

variable {ι : Type*} {R' : ι → Type*} [∀ k, CommRing (R' k)]
  (φ : ∀ k, R →+* R' k)
  (sep : ∀ x : R, (∀ k, φ k x = 0) → x = 0)
include sep

omit [Fintype F] in
theorem IsFlag.of_maps (h : ∀ k, IsFlag (A.map (φ k))) : IsFlag A where
  u := Matrix.ext fun i j => sep _ fun k => congrArg (fun M => M i j) (h k).u
  t := Matrix.ext fun i j => sep _ fun k => congrArg (fun M => M i j) (h k).t

theorem IsGood.of_maps
    (h : ∀ k, IsGood (A.map (φ k)) (b.map (φ k)) (b'.map (φ k)) (φ k s) (t.map (φ k))) :
    IsGood A b b' s t where
  flag := .of_maps φ sep fun k => (h k).flag
  pair := by
    ext i j
    refine sub_eq_zero.mp (sep _ fun k => ?_)
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun M => M i j) (show
      ((fblock A)ᵀ * b' * fblock A).map (φ k) = (s • b).map (φ k)
      by rw [map_pair_lhs, map_pair_rhs, (h k).pair]))
  t_eq := by
    ext i j
    refine sub_eq_zero.mp (sep _ fun k => ?_)
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun M => M i j) (h k).t_eq)

end sep

omit [Fintype F] in
theorem IsFlag.of_map (φ : R →+* S) (inj : Function.Injective φ)
    (h : IsFlag (A.map φ)) : IsFlag A :=
  .of_maps (fun _ : Unit => φ)
    (fun _ hx => inj ((hx ()).trans (map_zero φ).symm)) (fun _ => h)

theorem IsGood.of_map (φ : R →+* S) (inj : Function.Injective φ)
    (h : IsGood (A.map φ) (b.map φ) (b'.map φ) (φ s) (t.map φ)) :
    IsGood A b b' s t :=
  .of_maps (fun _ : Unit => φ)
    (fun _ hx => inj ((hx ()).trans (map_zero φ).symm)) (fun _ => h)

end map

variable [Fintype U] [Fintype F] [Fintype T]

section mul

variable {A B : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R}

namespace IsFlag

theorem mul (h : IsFlag A) (k : IsFlag B) : IsFlag (A * B) where
  u := toBlocks₂₁_mul_zero h.u k.u
  t := by
    rw [toBlocks₂₂_mul_upper h.u]
    exact toBlocks₁₂_mul_zero h.t k.t

theorem fblock_mul (h : IsFlag A) : fblock (A * B) = fblock A * fblock B := by
  rw [fblock, toBlocks₂₂_mul_upper h.u, toBlocks₁₁_mul_lower h.t]; rfl

theorem tblock_mul (h : IsFlag A) (k : IsFlag B) :
    tblock (A * B) = tblock A * tblock B := by
  rw [tblock, toBlocks₂₂_mul_upper h.u, toBlocks₂₂_mul_lower k.t]; rfl

end IsFlag

theorem IsGood.mul {b₀ b₁ b₂ : Matrix F F R} {s s' : R} {t t' : Matrix T T R}
    (h : IsGood A b₁ b₂ s t) (k : IsGood B b₀ b₁ s' t') :
    IsGood (A * B) b₀ b₂ (s * s') (t * t') where
  flag := h.flag.mul k.flag
  t_eq := by rw [h.flag.tblock_mul k.flag, h.t_eq, k.t_eq]
  pair := by
    rw [h.flag.fblock_mul, transpose_mul, Matrix.mul_assoc _ _ b₂,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (fblock B), h.pair,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, k.pair, mul_smul]

end mul

variable [DecidableEq U] [DecidableEq F] [DecidableEq T]
  {A B : GL (U ⊕ F ⊕ T) R}

omit [Fintype U] [Fintype T] in
theorem IsGood.one (b : Matrix F F R) :
    IsGood (1 : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R) b b 1 1 :=
  ⟨.one, by rw [fblock_one, transpose_one, Matrix.one_mul, Matrix.mul_one, one_smul],
   tblock_one⟩

namespace IsFlag

theorem gl_one : IsFlag (1 : GL (U ⊕ F ⊕ T) R).val := one

theorem gl_mul (h : IsFlag A.val) (k : IsFlag B.val) : IsFlag (A * B).val := h.mul k

theorem gl_map (h : IsFlag A.val) (φ : R →+* S) :
    IsFlag (GeneralLinearGroup.map φ A).val := h.map φ

variable (h : IsFlag A.val)

/-- Action on quotient. -/
def quot (h : IsFlag A.val) : GL (F ⊕ T) R := upperGL₂₂ A h.u

/-- F-block. -/
def fgl (h : IsFlag A.val) : GL F R := lowerGL₁₁ h.quot h.t

/-- T-block. -/
def tgl (h : IsFlag A.val) : GL T R := lowerGL₂₂ h.quot h.t

/-- Contragredient of quotient: action on measurement extension. -/
def extGL (h : IsFlag A.val) : GL (F ⊕ T) R := glDual h.quot

theorem gl_inv (h : IsFlag A.val) : IsFlag A⁻¹.val where
  u := toBlocks₂₁_units_inv h.u
  t := toBlocks₁₂_units_inv (A := h.quot) h.t

theorem quot_val : h.quot.val = A.val.toBlocks₂₂ := rfl

theorem quot_inv_val : h.quot⁻¹.val = A⁻¹.val.toBlocks₂₂ := rfl

theorem quot_one (h₁ : IsFlag (1 : GL (U ⊕ F ⊕ T) R).val) : h₁.quot = 1 :=
  Units.ext toBlocks₂₂_one

theorem quot_mul (k : IsFlag B.val) :
    (h.gl_mul k).quot = h.quot * k.quot :=
  Units.ext (toBlocks₂₂_mul_upper h.u)

theorem quot_inv : h.gl_inv.quot = h.quot⁻¹ := rfl

theorem quot_map (φ : R →+* S) :
    (h.gl_map φ).quot = GeneralLinearGroup.map φ h.quot := rfl

theorem fgl_val : h.fgl.val = fblock A.val := rfl

theorem fgl_inv_val : h.fgl⁻¹.val = fblock A⁻¹.val := rfl

theorem fgl_one (h₁ : IsFlag (1 : GL (U ⊕ F ⊕ T) R).val) : h₁.fgl = 1 :=
  Units.ext fblock_one

theorem fgl_mul (k : IsFlag B.val) :
    (h.gl_mul k).fgl = h.fgl * k.fgl :=
  Units.ext h.fblock_mul

theorem fgl_inv : h.gl_inv.fgl = h.fgl⁻¹ := rfl

theorem fgl_map (φ : R →+* S) :
    (h.gl_map φ).fgl = GeneralLinearGroup.map φ h.fgl := rfl

theorem tgl_val : h.tgl.val = tblock A.val := rfl

theorem tgl_inv_val : h.tgl⁻¹.val = tblock A⁻¹.val := rfl

theorem tgl_one (h₁ : IsFlag (1 : GL (U ⊕ F ⊕ T) R).val) : h₁.tgl = 1 :=
  Units.ext tblock_one

theorem tgl_mul (k : IsFlag B.val) :
    (h.gl_mul k).tgl = h.tgl * k.tgl :=
  Units.ext (h.tblock_mul k)

theorem tgl_inv : h.gl_inv.tgl = h.tgl⁻¹ := rfl

theorem tgl_map (φ : R →+* S) :
    (h.gl_map φ).tgl = GeneralLinearGroup.map φ h.tgl := rfl

theorem extGL_val : h.extGL.val = A⁻¹.val.toBlocks₂₂ᵀ := rfl

theorem extGL_inv_val : h.extGL⁻¹.val = A.val.toBlocks₂₂ᵀ := rfl

theorem extGL_one (h₁ : IsFlag (1 : GL (U ⊕ F ⊕ T) R).val) : h₁.extGL = 1 :=
  by rw [extGL, quot_one, map_one]

theorem extGL_mul (k : IsFlag B.val) :
    (h.gl_mul k).extGL = h.extGL * k.extGL :=
  by unfold extGL; rw [quot_mul h k, map_mul]

theorem extGL_inv : h.gl_inv.extGL = h.extGL⁻¹ := rfl

theorem extGL_map (φ : R →+* S) :
    (h.gl_map φ).extGL = GeneralLinearGroup.map φ h.extGL := rfl

theorem quot_congr (k : IsFlag B.val) (e : A = B) :
    h.quot = k.quot := by subst B; rfl

theorem fgl_congr (k : IsFlag B.val) (e : A = B) :
    h.fgl = k.fgl := by subst B; rfl

theorem tgl_congr (k : IsFlag B.val) (e : A = B) :
    h.tgl = k.tgl := by subst B; rfl

theorem extGL_congr (k : IsFlag B.val) (e : A = B) :
    h.extGL = k.extGL := by subst B; rfl

theorem extGL₂₁ : h.extGL.val.toBlocks₂₁ = 0 := by
  rw [extGL_val, toBlocks₂₁_transpose, h.gl_inv.t, transpose_zero]

theorem extGL₁₁ : h.extGL.val.toBlocks₁₁ = (glDual h.fgl).val := rfl

theorem extGL₂₂ : h.extGL.val.toBlocks₂₂ = (glDual h.tgl).val := rfl

end IsFlag

variable {b b' : Matrix F F R} {s : R} {t : Matrix T T R}

/-- Pairing intertwines writer action. -/
theorem IsGood.extGL_pair (h : IsGood A.val b b' s t) :
    b' * fblock A.val = h.flag.extGL.val.toBlocks₁₁ * (s • b) := by
  have e : h.flag.extGL.val.toBlocks₁₁ * (fblock A.val)ᵀ = 1 := by
    change (h.flag.fgl⁻¹.val)ᵀ * (h.flag.fgl.val)ᵀ = 1
    rw [← transpose_mul, Units.mul_inv, transpose_one]
  rw [← h.pair, Matrix.mul_assoc (fblock A.val)ᵀ, ← Matrix.mul_assoc, e, Matrix.one_mul]

theorem IsGood.extGL₂₂ {t : GL T R} (h : IsGood A.val b b' s t.val) :
    h.flag.extGL.val.toBlocks₂₂ = (glDual t).val := by
  rw [h.flag.extGL₂₂, show h.flag.tgl = t from Units.ext h.t_eq]

theorem IsGood.gl_inv {t : GL T R} (h : IsGood A.val b b' s t.val)
    {s' : R} (hs : s' * s = 1) :
    IsGood A⁻¹.val b' b s' t⁻¹.val where
  flag := h.flag.gl_inv
  t_eq := by
    change h.flag.tgl⁻¹.val = _
    rw [show h.flag.tgl = t from Units.ext h.t_eq]
  pair := by
    have e : fblock A.val * fblock A⁻¹.val = 1 := h.flag.fgl.mul_inv
    have eb : b = s' • (s • b) := by rw [← mul_smul, hs, one_smul]
    rw [eb, Matrix.mul_smul, Matrix.smul_mul]
    change s' • (h.flag.extGL.val.toBlocks₁₁ * (s • b) * _) = _
    rw [← h.extGL_pair, Matrix.mul_assoc, e, Matrix.mul_one]

end OAI.NumberTheory.Transcendence.MumfordTate.M

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Matrix

variable {U F T R : Type*}

/-- Reader vector from cusp class. -/
def readVec (x : (U ⊕ F ⊕ T) → R) : F ⊕ T → R := x ∘ Sum.inr

/-- F component. -/
def fpart (x : (U ⊕ F ⊕ T) → R) : F → R := readVec x ∘ Sum.inl

variable [CommRing R] [Fintype U] [Fintype F] [Fintype T]

namespace IsFlag

section

variable {A : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R}

theorem readVec_mulVec (h : IsFlag A) (x : (U ⊕ F ⊕ T) → R) :
    readVec (A *ᵥ x) = A.toBlocks₂₂ *ᵥ readVec x :=
  mulVec_comp_inr_of_zero h.u x

theorem fpart_mulVec (h : IsFlag A) (x : (U ⊕ F ⊕ T) → R) :
    fpart (A *ᵥ x) = fblock A *ᵥ fpart x := by
  rw [fpart, h.readVec_mulVec, mulVec_comp_inl_of_zero h.t]
  rfl

end

end IsFlag

variable [DecidableEq U] [DecidableEq F] [DecidableEq T]
  {A : GL (U ⊕ F ⊕ T) R} {b b' : Matrix F F R} {s : R} {t : Matrix T T R}

/-- Reader transforms as a row on the extension. -/
theorem IsFlag.reader (h : IsFlag A.val) (x : (U ⊕ F ⊕ T) → R) :
    readVec x ᵥ* h.extGL⁻¹.val = readVec (A.val *ᵥ x) := by
  rw [h.readVec_mulVec, h.extGL_inv_val, vecMul_transpose]

/-- Writer transforms as a column, up to multiplier. -/
theorem IsGood.writer (h : IsGood A.val b b' s t)
    (x : (U ⊕ F ⊕ T) → R) :
    h.flag.extGL.val.toBlocks₁₁ *ᵥ (s • (b *ᵥ fpart x)) =
      b' *ᵥ fpart (A.val *ᵥ x) := by
  rw [← smul_mulVec, mulVec_mulVec, ← h.extGL_pair, h.flag.fpart_mulVec, mulVec_mulVec]

end OAI.NumberTheory.Transcendence.MumfordTate.M
