module

public import OAI.Analysis.Fourier.SpectralProjectors
public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.RootExpansions
public import OAI.LinearAlgebra.Matrix.Toeplitz

/-!
# Composition of Fourier frame transports

At a primitive root of unity, the transitions compose and invert. The determinant is the ratio
of endpoint frame determinants raised to the truncation degree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

open OAI.LinearAlgebra.Matrix (truncatedMul translateJet permuteJets truncatedMul_mul
  truncatedMul_one translateJet_zero truncatedMul_pmat translateJet_add
  commute_permuteJets_translateJet det_translateJet det_truncatedMul)

open OAI.Analysis.Fourier
open Polylogarithm Matrix PolyAction PowerSeries
open Equiv (Perm)
open scoped Kronecker

variable {s : Shape} {c : s.Code} {i : s.Q} {N : ℕ}
variable [NeZero N] {m : Type}
variable (D : ℕ) (p : GL s.Wire (ZMod N) →* Perm m)

lemma sheetAction_add (c : s.Code) (i : s.Q) (d e : s.Sheet c i (ZMod N) → ZMod N) :
    sheetAction p c i (d+e) = sheetAction p c i d * sheetAction p c i e := by
  rw [sheetAction, s.G_add, map_mul]; rfl

omit [NeZero N] in
lemma translationAction_add (i : s.Q) (d e : Unit → ZMod N) :
    translationAction p i (d+e) = translationAction p i d * translationAction p i e := by
  rw [translationAction, Pi.add_apply, Pi.single_add, s.trans_add, map_mul]; rfl

variable [Fintype m] [DecidableEq m]

section
variable {A : Type*} [CommRing A] [Algebra ℂ A]

lemma map_frameMatrix {B : Type*} [CommRing B] [Algebra ℂ B] (σ : A →ₐ[ℂ] B)
    (ζ : ℂ) (r : A) (w : s.Sheet c i (ZMod N) → A) :
    (frameMatrix p ζ r w).map σ = frameMatrix p ζ (σ r) (σ ∘ w) := by
  rw [frameMatrix, Matrix.map_mul, map_characterMatrix, map_characterMatrix]
  rfl

variable [Inv A] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
include hζ

lemma frameMatrix_mul_inv {r : A} {w : s.Sheet c i (ZMod N) → A}
    (hr : r * r⁻¹ = 1) (hw : ∀ e, w e * (w e)⁻¹ = 1) :
    frameMatrix p ζ r w * frameMatrixInv p ζ r w = 1 := by
  unfold frameMatrix frameMatrixInv
  rw [← mul_assoc, mul_assoc (characterMatrix ζ (sheetAction p c i) _), ← characterMatrix_mul hζ (translationAction_add p i),
      show ((fun _ => r) * fun _ => r⁻¹) = (1 : Unit → A) from funext fun _ => hr,
      characterMatrix_one hζ (translationAction_add p i), mul_one, ← characterMatrix_mul hζ (sheetAction_add p c i),
      show w * w⁻¹ = 1 from funext hw, characterMatrix_one hζ (sheetAction_add p c i)]

lemma frameMatrixInv_mul {r : A} {w : s.Sheet c i (ZMod N) → A}
    (hr : r * r⁻¹ = 1) (hw : ∀ e, w e * (w e)⁻¹ = 1) :
    frameMatrixInv p ζ r w * frameMatrix p ζ r w = 1 :=
  mul_eq_one_comm.mp (frameMatrix_mul_inv p hζ hr hw)

end

abbrev seriesFrame (ζ : ℂ) (a : EndpointSeries s c i N) : Matrix m m ℂ⟦X⟧ :=
  frameMatrix p ζ (a.v i).val (fun e => (a.w e).val)

abbrev seriesFrameInv (ζ : ℂ) (a : EndpointSeries s c i N) : Matrix m m ℂ⟦X⟧ :=
  frameMatrixInv p ζ (a.v i).val (fun e => (a.w e).val)

lemma transitionMatrix_def (ζ : ℂ) (a b : EndpointSeries s c i N) :
    transitionMatrix D p ζ a b = truncatedMul D (seriesFrame p ζ b) * translateJet m D (b.x - a.x) * truncatedMul D (seriesFrameInv p ζ a) :=
  rfl

variable {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)

lemma constantCoeff_seriesFrame {a : EndpointRoots s c i N} (ha : a.Good ζ) :
    (seriesFrame p ζ (a.expand ζ)).map constantCoeff = frameMatrix p ζ (a.r i) a.w := by
  let cc : ℂ⟦X⟧ →ₐ[ℂ] ℂ := { constantCoeff with commutes' := fun _ => constantCoeff_C _ }
  change (seriesFrame _ _ _).map cc = _
  rw [seriesFrame, map_frameMatrix,
      show cc (((a.expand ζ).v i).val) = _ from ha.v_cc i,
      show cc ∘ (fun e => ((a.expand ζ).w e).val) = a.w from funext ha.w_cc]

include hζ

lemma seriesFrame_mul_inv (a : EndpointSeries s c i N) :
    seriesFrame p ζ a * seriesFrameInv p ζ a = 1 :=
  have hu (u : (ℂ⟦X⟧)ˣ) : u.val * (u.val)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (u.isUnit.map constantCoeff).ne_zero
  frameMatrix_mul_inv p hζ (hu _) (fun _ => hu _)

lemma seriesFrameInv_mul (a : EndpointSeries s c i N) :
    seriesFrameInv p ζ a * seriesFrame p ζ a = 1 :=
  mul_eq_one_comm.mp (seriesFrame_mul_inv p hζ a)

lemma constantCoeff_seriesFrameInv {a : EndpointRoots s c i N} (ha : a.Good ζ) :
    (seriesFrameInv p ζ (a.expand ζ)).map constantCoeff = frameMatrixInv p ζ (a.r i) a.w := by
  have hu := frameMatrix_mul_inv p hζ (mul_inv_cancel₀ (ha.r_ne i))
    (w := a.w) (fun e => mul_inv_cancel₀ (ha.w_ne e))
  conv_lhs => rw [← mul_one ((seriesFrameInv _ _ _).map _), ← hu]
  rw [← mul_assoc, ← constantCoeff_seriesFrame p ha, ← Matrix.map_mul, seriesFrameInv_mul p hζ,
      Matrix.map_one _ (map_zero _) (map_one _), one_mul]

lemma transitionMatrix_self (a : EndpointSeries s c i N) : transitionMatrix D p ζ a a = 1 := by
  rw [transitionMatrix_def, sub_self, translateJet_zero, mul_one, ← truncatedMul_mul, seriesFrame_mul_inv p hζ, truncatedMul_one]

lemma transitionMatrix_mul_truncatedMul (a b : EndpointSeries s c i N) :
    transitionMatrix D p ζ a b * truncatedMul D (seriesFrame p ζ a) =
      truncatedMul D (seriesFrame p ζ b) * translateJet m D (b.x - a.x) := by
  rw [transitionMatrix_def, mul_assoc, ← truncatedMul_mul, seriesFrameInv_mul p hζ, truncatedMul_one, mul_one]

lemma transitionMatrix_mul (a b u : EndpointSeries s c i N) :
    transitionMatrix D p ζ b u * transitionMatrix D p ζ a b = transitionMatrix D p ζ a u := by
  rw [transitionMatrix_def _ _ _ a b, ← mul_assoc, ← mul_assoc, transitionMatrix_mul_truncatedMul _ _ hζ,
      mul_assoc (truncatedMul _ _), ← translateJet_add, sub_add_sub_cancel]
  rfl

lemma transitionUnit_val (a b : EndpointSeries s c i N) : (transitionUnit D p ζ a b).val = transitionMatrix D p ζ a b := by
  have hu : IsUnit (transitionMatrix D p ζ a b) := ⟨⟨transitionMatrix D p ζ a b, transitionMatrix D p ζ b a,
    by rw [transitionMatrix_mul _ _ hζ, transitionMatrix_self _ _ hζ],
    by rw [transitionMatrix_mul _ _ hζ, transitionMatrix_self _ _ hζ]⟩, rfl⟩
  rw [transitionUnit, dite_eq_left hu]
  rfl

lemma rootTransport_val (a b : EndpointRoots s c i N) :
    (rootTransport D p ζ a b).val = transitionMatrix D p ζ (a.expand ζ) (b.expand ζ) :=
  transitionUnit_val D p hζ _ _

lemma rootTransport_self (a : EndpointRoots s c i N) : rootTransport D p ζ a a = 1 :=
  Units.ext ((rootTransport_val D p hζ a a).trans (transitionMatrix_self D p hζ _))

lemma rootTransport_mul (a b u : EndpointRoots s c i N) :
    rootTransport D p ζ b u * rootTransport D p ζ a b = rootTransport D p ζ a u := by
  apply Units.ext
  rw [Units.val_mul, rootTransport_val _ _ hζ, rootTransport_val _ _ hζ, rootTransport_val _ _ hζ, transitionMatrix_mul _ _ hζ]

lemma rootTransport_inv (a b : EndpointRoots s c i N) :
    (rootTransport D p ζ a b)⁻¹ = rootTransport D p ζ b a := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [rootTransport_mul _ _ hζ, rootTransport_self _ _ hζ]

lemma det_rootTransport {a b : EndpointRoots s c i N} (ha : a.Good ζ) (hb : b.Good ζ) :
    (rootTransport D p ζ a b).val.det =
      (frameMatrix p ζ (b.r i) b.w).det ^ D * (frameMatrixInv p ζ (a.r i) a.w).det ^ D := by
  rw [rootTransport_val _ _ hζ, transitionMatrix_def, det_mul, det_mul, det_translateJet, mul_one,
      det_truncatedMul, det_truncatedMul, constantCoeff_seriesFrame p hb, constantCoeff_seriesFrameInv p hζ ha]

/-- To splice gate covariance at the two endpoints, the right permutation of the
mast must agree; the left permutations can be different. -/
lemma transitionMatrix_relabel {ζ' : ℂ} (hζ' : IsPrimitiveRoot ζ' N)
    {a b a' b' : EndpointSeries s c i N} (hx : a'.x = a.x) (hy : b'.x = b.x)
    (g h k : Perm m)
    (ha : g.pmat ℂ⟦X⟧ * seriesFrame p ζ a = seriesFrame p ζ' a' * k.pmat ℂ⟦X⟧)
    (hb : h.pmat ℂ⟦X⟧ * seriesFrame p ζ b = seriesFrame p ζ' b' * k.pmat ℂ⟦X⟧) :
    (permuteJets D h).val * transitionMatrix D p ζ a b = transitionMatrix D p ζ' a' b' * (permuteJets D g).val := by
  have hu : IsUnit (truncatedMul D (seriesFrame p ζ a)) := ⟨⟨truncatedMul D (seriesFrame p ζ a), truncatedMul D (seriesFrameInv p ζ a),
    by rw [← truncatedMul_mul, seriesFrame_mul_inv p hζ, truncatedMul_one],
    by rw [← truncatedMul_mul, seriesFrameInv_mul p hζ, truncatedMul_one]⟩, rfl⟩
  apply hu.mul_left_inj.mp
  rw [mul_assoc, mul_assoc, transitionMatrix_mul_truncatedMul _ _ hζ, ← mul_assoc (permuteJets _ _).val,
      ← truncatedMul_pmat, ← truncatedMul_pmat, ← truncatedMul_mul, ← truncatedMul_mul, ha, hb,
      truncatedMul_mul, truncatedMul_mul, truncatedMul_pmat, ← mul_assoc (transitionMatrix _ _ _ _ _), transitionMatrix_mul_truncatedMul _ _ hζ',
      mul_assoc, mul_assoc, (commute_permuteJets_translateJet ..).eq, hx, hy]

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
