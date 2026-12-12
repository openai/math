module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.RHSystem
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Flag

/-!
# Flag triangularization
-/

@[expose] public section
noncomputable section

open Polynomial Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

open Groups

variable {B : L.Base} {S : Subalgebra ℚ (Route B → ℂ)}

variable {U F T : Type*} [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
  [Fintype T] [DecidableEq T]

section

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Integral and upper triangular. -/
def IntegralUpper (x : GL (U ⊕ L) ℂ) : Prop :=
  ∃ H : GL (U ⊕ L) ℤ, H.val.toBlocks₂₁ = 0 ∧ GeneralLinearGroup.map (algebraMap ℤ ℂ) H = x

lemma IntegralUpper.shape {x : GL (U ⊕ L) ℂ} (h : IntegralUpper x) :
    x.val.toBlocks₂₁ = 0 ∧ x.val.toBlocks₁₁.det ^ 2 = 1 := by
  obtain ⟨H,hH,rfl⟩ := h
  constructor
  · change H.val.toBlocks₂₁.map (algebraMap ℤ ℂ) = _
    rw [hH, Matrix.map_zero _ (map_zero _)]
  have e : H.val.toBlocks₁₁.det ^ 2 = 1 :=
    congrArg Units.val (Int.units_sq (GeneralLinearGroup.det (upperGL₁₁ H hH)))
  change ((algebraMap ℤ ℂ).mapMatrix H.val.toBlocks₁₁).det ^ 2 = _
  rw [← RingHom.map_det, ← map_pow, e, map_one]

variable {A : Route B → GL (U ⊕ L) ℂ} (h : ∀ r, (A r).val.toBlocks₂₁ = 0)

def lowerQuot (h : ∀ r, (A r).val.toBlocks₂₁ = 0) (r : Route B) : GL L ℂ :=
  upperGL₂₂ (A r) (h r)

lemma monoAt_lowerQuot (r s : Route B) :
    (monoAt (lowerQuot h) r s).val = (monoAt A r s).val.toBlocks₂₂ :=
  (toBlocks₂₂_mul_upper (toBlocks₂₁_units_inv (h r))).symm

lemma jump_lowerQuot (σ : ℂ ≃+* ℂ) :
    (jump (lowerQuot h) σ).val = (jump A σ).val.toBlocks₂₂ :=
  (toBlocks₂₂_mul_upper (toBlocks₂₁_units_inv (h .base)) (B := (A .base).val.map (σ : ℂ →+* ℂ))).symm

lemma FundamentalIn.lowerQuot (k : FundamentalIn S A) :
    FundamentalIn S (lowerQuot h) := by
  have ef (r : Route B) :
      (fundamental (RH.lowerQuot h) r).val = (fundamental A r).val.toBlocks₂₂ :=
    (toBlocks₂₂_mul_upper (h r)).symm
  have eb (r : Route B) :
      (fundamental (RH.lowerQuot h) r)⁻¹.val = (fundamental A r)⁻¹.val.toBlocks₂₂ := by
    simp only [fundamental, _root_.mul_inv_rev, inv_inv]
    exact (toBlocks₂₂_mul_upper (h _)).symm
  constructor
  · simp_rw [ef]
    exact fun i j => k.val (.inr i) (.inr j)
  simp_rw [eb]
  exact fun i j => k.inv (.inr i) (.inr j)

end

section

variable {A : Route B → GL U ℂ}

/-- Dual of multivalued matrix. -/
def dualize (A : Route B → GL U ℂ) (r : Route B) := glDual (A r)

lemma monoAt_dualize (r s : Route B) :
    monoAt (dualize A) r s = glDual (monoAt A r s) := by
  rw [monoAt, monoAt, map_mul, map_inv]; rfl

lemma jump_dualize (σ : ℂ ≃+* ℂ) : jump (dualize A) σ = glDual (jump A σ) := by
  rw [jump, jump, map_mul, map_inv]; rfl

lemma FundamentalIn.dualize (k : FundamentalIn S A) :
    FundamentalIn S (dualize A) := by
  have e (r : Route B) : fundamental (RH.dualize A) r = glDual (fundamental A r) := by
    rw [fundamental, fundamental, map_mul, map_inv]; rfl
  constructor
  · simp_rw [e]
    exact k.inv.transpose
  simp_rw [e]
  exact k.val.transpose

lemma dualize_regauge (G : GL U ℚ[X]) (r : Route B) :
    glDual (regauge G (dualize A) r) = regauge (glDual G) A r := by
  rw [regauge, map_mul]; rfl

end

/-- Integrally flag-shaped. -/
def IntegralFlag (x : GL (U ⊕ F ⊕ T) ℂ) : Prop :=
  ∃ H : GL (U ⊕ F ⊕ T) ℤ, IsFlag H.val ∧ GeneralLinearGroup.map (algebraMap ℤ ℂ) H = x

lemma IntegralFlag.upper {x : GL (U ⊕ F ⊕ T) ℂ} (h : IntegralFlag x) : IntegralUpper x :=
  h.imp fun _ k => ⟨k.1.u, k.2⟩

lemma IntegralFlag.ext {x : GL (U ⊕ F ⊕ T) ℂ} (h : IntegralFlag x)
    (y : GL (F ⊕ T) ℂ) (e : y.val = x.val.toBlocks₂₂) :
    IntegralUpper (glDual y) := by
  obtain ⟨H,hH,rfl⟩ := h
  rw [show y = GeneralLinearGroup.map (algebraMap ℤ ℂ) hH.quot from Units.ext e]
  exact ⟨hH.extGL, hH.extGL₂₁, rfl⟩

variable {A : Route B → GL (U ⊕ F ⊕ T) ℂ}

lemma from_lowerQuot (h : ∀ r, (A r).val.toBlocks₂₁ = 0)
    (G : GL (F ⊕ T) ℚ[X]) (r : Route B)
    (e : (regauge G (lowerQuot h) r).val.toBlocks₁₂ = 0) :
    IsFlag (regauge (glSum (1,G)) A r).val := by
  rw [regauge, map_glSum, map_one, Units.val_mul, glSum_val]
  constructor
  · exact toBlocks₂₁_mul_zero rfl (h r)
  rw [toBlocks₂₂_mul_upper rfl]; exact e

/-- Integral monodromy and jump flag preservation give an intertwiner
in polynomial bases preserving the flag. -/
theorem find_flag (pv : PV S) (k : FundamentalIn S A)
    (hm : ∀ r s : Route B, r.z = s.z → IntegralFlag (monoAt A r s))
    (hj : ∀ σ, IsFlag (jump A σ).val) :
    ∃ G : GL (U ⊕ F ⊕ T) ℚ[X], ∀ r, IsFlag (regauge G A r).val := by
  obtain ⟨H,h⟩ := triangularize pv k (fun σ => (hj σ).u)
    (fun r s e => (hm r s e).upper.shape)
  obtain ⟨G,hG⟩ := triangularize pv ((k.regauge H pv).lowerQuot h).dualize
    (fun σ => by
      rw [jump_dualize, show jump (lowerQuot h) σ = (hj σ).quot by
        apply Units.ext
        rw [jump_lowerQuot, jump_regauge]; rfl]
      exact (hj σ).extGL₂₁)
    (fun r s e => by
      rw [monoAt_dualize]
      exact ((hm r s e).ext _ (by rw [monoAt_lowerQuot, monoAt_regauge _ _ e])).shape)
  refine ⟨glSum (1,glDual G) * H, fun r => ?_⟩
  rw [regauge_mul]
  apply from_lowerQuot h
  rw [← dualize_regauge, glDual_val, toBlocks₁₂_transpose,
    toBlocks₂₁_units_inv (hG r), transpose_zero]

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.IsFlag

variable {U F T R : Type*} [CommRing R] {X Y : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R}

theorem sub (h : IsFlag X) (k : IsFlag Y) : IsFlag (X - Y) where
  u := show X.toBlocks₂₁ - Y.toBlocks₂₁ = 0 by rw [h.u,k.u,sub_self]
  t := show X.toBlocks₂₂.toBlocks₁₂ - Y.toBlocks₂₂.toBlocks₁₂ = 0 by rw [h.t,k.t,sub_self]

theorem smul (h : IsFlag X) (c : R) : IsFlag (c • X) where
  u := show c • X.toBlocks₂₁ = 0 by rw [h.u,smul_zero]
  t := show c • X.toBlocks₂₂.toBlocks₁₂ = 0 by rw [h.t,smul_zero]

theorem neg (h : IsFlag X) : IsFlag (-X) := by simpa using h.smul (-1)

variable [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F] [Fintype T] [DecidableEq T]

theorem det (h : IsFlag X) :
    X.det = X.toBlocks₁₁.det * ((fblock X).det * (tblock X).det) := by
  conv_lhs =>
    rw [← fromBlocks_toBlocks X, h.u, det_fromBlocks_zero₂₁,
      ← fromBlocks_toBlocks X.toBlocks₂₂, h.t, det_fromBlocks_zero₁₂]
  rfl

theorem det_sub_smul (h : IsFlag X) (c : R) :
    (X - c • 1).det = (X.toBlocks₁₁ - c • 1).det *
      ((fblock X - c • 1).det * (tblock X - c • 1).det) := by
  rw [(h.sub (IsFlag.one.smul c)).det]
  let I : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R := 1
  change (X.toBlocks₁₁ - c • I.toBlocks₁₁).det *
    ((fblock X - c • fblock I).det * (tblock X - c • tblock I).det) = _
  dsimp only [I]
  rw [toBlocks₁₁_one, fblock_one, tblock_one]

end OAI.NumberTheory.Transcendence.MumfordTate.M.IsFlag

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

variable {B : L.Base} {S : Subalgebra ℚ (Route B → ℂ)}
  {U F T : Type*} [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
  [Fintype T] [DecidableEq T]
  {M : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) ℚ[X]} {A : Route B → GL (U ⊕ F ⊕ T) ℂ}

lemma Canonical.fblock (h : Canonical B M) (k : IsFlag M) :
    Canonical B (fblock M) := by
  intro z hz u e
  apply h z hz u
  rw [(k.map _).det_sub_smul, fblock_map, e, zero_mul, mul_zero]

lemma Canonical.tblock (h : Canonical B M) (k : IsFlag M) :
    Canonical B (tblock M) := by
  intro z hz u e
  apply h z hz u
  rw [(k.map _).det_sub_smul, tblock_map, e, mul_zero, mul_zero]

/-- Flag-compatible in all continuations. -/
def Flagged (A : Route B → GL (U ⊕ F ⊕ T) ℂ) : Prop := ∀ r, IsFlag (A r).val

namespace Flagged

variable (h : Flagged A)

lemma conn_flag (h : Flagged A) (k : Solution M A) (r : Route B) : IsFlag (r.conn M) := by
  have d (i j) (hz : ∀ s, (A s).val i j = 0) :
      (-(r.conn M * (A r).val)) i j = 0 :=
    (HasD.matrix.mp k.hasD i j r).unique (by
      simp only [hz]
      exact hasDerivAt_const _ _)
  have e : IsFlag (-(r.conn M * (A r).val)) :=
    ⟨Matrix.ext fun i j => d (.inr i) (.inl j)
        (fun s => congrArg (fun Y => Y i j) (h s).u),
     Matrix.ext fun i j => d (.inr (.inl i)) (.inr (.inr j))
        (fun s => congrArg (fun Y => Y i j) (h s).t)⟩
  have := e.neg.mul (h r).gl_inv
  rwa [neg_neg, mul_assoc, Units.mul_inv, mul_one] at this

lemma coeff_flag (h : Flagged A) (k : Solution M A) : IsFlag M := by
  apply IsFlag.of_maps (fun r : Route B => r.ev)
    (fun _ hx => eq_of_routes B (fun r => (hx r).trans (map_zero _).symm))
  intro r
  have := (h.conn_flag k r).smul r.d
  rwa [Route.conn, conn, smul_inv_smul₀ r.d_ne] at this

def fMat (h : Flagged A) (r : Route B) : GL F ℂ := (h r).fgl

lemma fMono (r s : Route B) : (monoAt h.fMat r s).val = fblock (monoAt A r s).val :=
  congrArg Units.val ((h r).gl_inv.fgl_mul (h s)).symm

lemma fJump (σ : ℂ ≃+* ℂ) : (jump h.fMat σ).val = fblock (jump A σ).val :=
  congrArg Units.val
    ((h .base).gl_inv.fgl_mul ((h .base).gl_map (σ : ℂ →+* ℂ))).symm

lemma fSolution (k : Solution M A) : Solution (fblock M) h.fMat := by
  refine HasD.matrix.mpr fun i j => ?_
  refine (HasD.matrix.mp k.hasD (.inr (.inl i)) (.inr (.inl j))).congr_deriv fun r => ?_
  change (-fblock (r.conn M * (A r).val)) i j = _
  rw [(h.conn_flag k r).fblock_mul]
  rfl

lemma fModel (k : Model S M A) : Model S (fblock M) h.fMat := by
  have e (r : Route B) :
      fundamental h.fMat r = ((h r).gl_mul (h .base).gl_inv).fgl :=
    ((h r).fgl_mul (h .base).gl_inv).symm
  refine ⟨⟨?_, ?_⟩, k.pv, k.canonical.fblock (h.coeff_flag k.sol), h.fSolution k.sol⟩
  · simp_rw [e]
    exact fun i j => k.val (.inr (.inl i)) (.inr (.inl j))
  simp_rw [e]
  exact fun i j => k.inv (.inr (.inl i)) (.inr (.inl j))

def tMat (h : Flagged A) (r : Route B) : GL T ℂ := (h r).tgl

lemma tMono (r s : Route B) : (monoAt h.tMat r s).val = tblock (monoAt A r s).val :=
  congrArg Units.val ((h r).gl_inv.tgl_mul (h s)).symm

lemma tJump (σ : ℂ ≃+* ℂ) : (jump h.tMat σ).val = tblock (jump A σ).val :=
  congrArg Units.val
    ((h .base).gl_inv.tgl_mul ((h .base).gl_map (σ : ℂ →+* ℂ))).symm

lemma tSolution (k : Solution M A) : Solution (tblock M) h.tMat := by
  refine HasD.matrix.mpr fun i j => ?_
  refine (HasD.matrix.mp k.hasD (.inr (.inr i)) (.inr (.inr j))).congr_deriv fun r => ?_
  change (-tblock (r.conn M * (A r).val)) i j = _
  rw [(h.conn_flag k r).tblock_mul (h r)]
  rfl

lemma tModel (k : Model S M A) : Model S (tblock M) h.tMat := by
  have e (r : Route B) :
      fundamental h.tMat r = ((h r).gl_mul (h .base).gl_inv).tgl :=
    ((h r).tgl_mul (h .base).gl_inv).symm
  refine ⟨⟨?_, ?_⟩, k.pv, k.canonical.tblock (h.coeff_flag k.sol), h.tSolution k.sol⟩
  · simp_rw [e]
    exact fun i j => k.val (.inr (.inr i)) (.inr (.inr j))
  simp_rw [e]
  exact fun i j => k.inv (.inr (.inr i)) (.inr (.inr j))

end Flagged

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
