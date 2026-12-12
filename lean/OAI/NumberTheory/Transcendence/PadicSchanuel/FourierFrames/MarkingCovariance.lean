module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.TransportComposition
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Monodromy

/-!
# Fourier frames under changes of marking

Changing the primitive root of unity and the coordinate roots acts by constant row and column
permutations. In a single-coordinate continuation, the return label gives the row action.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

open OAI.LinearAlgebra.Matrix (permuteJets)

open OAI.Analysis.Fourier
open Polylogarithm Matrix PolyAction PowerSeries
open Equiv (Perm)
open scoped Kronecker

variable {s : Shape} {c : s.Code} {i : s.Q} {N : ℕ}
variable [NeZero N] {m : Type} [Fintype m] [DecidableEq m]
variable (p : GL s.Wire (ZMod N) →* Perm m)

section
variable {A : Type*} [CommSemiring A] [Algebra ℂ A]
variable {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
variable (χ : (ZMod N)ˣ) (d : s.Q → ZMod N)
include hζ

private lemma relabel_sheetCharacterMatrix (w : s.Sheet c i (ZMod N) → A) :
    (p (s.twist χ d)).pmat A * characterMatrix ζ (sheetAction p c i) w =
      characterMatrix (ζ ^ χ.val.val) (sheetAction p c i) (w ∘ s.relabel c i χ d) *
        (p (s.twist χ d)).pmat A := by
  apply characterMatrix_relabel hζ
  intro e
  rw [sheetAction, sheetAction, ← map_mul, ← map_mul, s.twist_mul_G]

private lemma relabel_translationCharacterMatrix (i : s.Q) (r : A) :
    (p (s.twist χ d)).pmat A * characterMatrix ζ (translationAction p i) (fun _ => r) =
      characterMatrix (ζ ^ χ.val.val) (translationAction p i) (fun _ => r) * (p (s.twist χ d)).pmat A := by
  refine characterMatrix_relabel hζ χ 1 _ ?_ _
  intro e
  rw [translationAction, translationAction, ← map_mul, ← map_mul, s.twist_mul_trans, ← Pi.single_smul]
  rfl

private lemma relabel_translationCharacterMatrix' (i : s.Q) (r : A) :
    (p (s.twist χ d)).pmat A * characterMatrix ζ (translationAction p i) (fun _ => r) =
      characterMatrix (ζ ^ χ.val.val) (translationAction p i) (fun _ => algebraMap ℂ A (ζ ^ (d i).val) * r) *
        (p (s.twist χ (d - Pi.single i (d i)))).pmat A := by
  let d₀ := d - Pi.single i (d i)
  have eq : p (s.twist χ d) = p (s.twist χ d₀) * translationAction p i (fun _ => d i) := by
    rw [translationAction, ← map_mul]
    unfold Shape.twist
    rw [mul_assoc, ← s.trans_add, show d₀ + Pi.single i (d i) = d from sub_add_cancel ..]
  rw [eq, Equiv.pmat_mul_perm, ← characterMatrix_phase hζ (translationAction_add p i), mul_assoc,
      ← characterMatrix_mul hζ (translationAction_add p i)]
  exact relabel_translationCharacterMatrix p hζ χ d₀ i _

lemma frameMatrix_relabel (r : A) (w : s.Sheet c i (ZMod N) → A) :
    (p (s.twist χ d)).pmat A * frameMatrix p ζ r w =
      frameMatrix p (ζ ^ χ.val.val) (algebraMap ℂ A (ζ ^ (d i).val) * r)
        (w ∘ s.relabel c i χ d) *
      (p (s.twist χ (d - Pi.single i (d i)))).pmat A := by
  unfold frameMatrix
  rw [← mul_assoc, relabel_sheetCharacterMatrix p hζ, mul_assoc, relabel_translationCharacterMatrix' p hζ, mul_assoc]

lemma frameMatrix_sheetAction (δ : s.Sheet c i (ZMod N) → ZMod N)
    (r : A) (w : s.Sheet c i (ZMod N) → A) :
    (p (s.G c i δ)).pmat A * frameMatrix p ζ r w =
      frameMatrix p ζ r (fun j => algebraMap ℂ A (ζ ^ (δ j).val) * w j) := by
  unfold frameMatrix
  rw [← mul_assoc, ← sheetAction, ← characterMatrix_phase hζ (sheetAction_add p c i),
      ← characterMatrix_mul hζ (sheetAction_add p c i)]
  rfl

lemma frameMatrix_continue (t : ZMod N) (δ : s.Sheet c i (ZMod N) → ZMod N)
    {r r' : ℂ} {w w' : s.Sheet c i (ZMod N) → ℂ}
    (hr : r' = ζ ^ t.val * r)
    (hw : ∀ j, w' j = ζ ^ (δ j).val * w (s.relabel c i 1 (Pi.single i t) j)) :
    frameMatrix p ζ r' w' =
      (p (s.G c i δ * s.trans (Pi.single i t))).pmat ℂ * frameMatrix p ζ r w := by
  have h := frameMatrix_relabel p hζ 1 (Pi.single i t) r w
  have h1 : ζ ^ (1 : ZMod N).val = ζ := by
    rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_one]
  simp only [Shape.twist, inv_one, Shape.scale_one, one_mul, Units.val_one, h1,
    Pi.single_eq_same, Algebra.algebraMap_self, RingHom.id_apply, sub_self,
    Shape.trans_zero, map_one, Equiv.pmat_one, mul_one] at h
  rw [hr, funext hw, map_mul, Equiv.pmat_mul_perm, mul_assoc, h, frameMatrix_sheetAction p hζ]
  rfl

lemma phase_monoEval (u : s.Q →₀ ℕ) :
    monoEval u (fun j => ζ ^ (d j).val) = ζ ^ (dot u d).val := by
  rw [monoEval_prod, dot_sum, powVal_sum hζ]
  simp_rw [← powVal_nsmul hζ, nsmul_eq_mul]

lemma relabel_mono (e : s.Sheet c i (ZMod N)) {v v' : s.Q → A}
    (hv : ∀ j, v' j = algebraMap ℂ A (ζ ^ (d j).val) * v j) :
    algebraMap ℂ A ((ζ ^ χ.val.val) ^ (-e.2).val) * monoEval e.1.val v' =
      algebraMap ℂ A (ζ ^ (-(s.relabel c i χ d e).2).val) *
        monoEval (s.relabel c i χ d e).1.val v := by
  have eq : v' = (fun j => algebraMap ℂ A (ζ ^ (d j).val)) * v := funext hv
  rw [eq, monoEval_mul, ← map_monoEval, phase_monoEval hζ, ← mul_assoc, ← map_mul,
      ← powVal_mul hζ, ← powVal_add hζ, mul_neg,
      show -(s.relabel c i χ d e).2 = -(χ.val * e.2) + dot e.1.val d by
        simp only [Shape.relabel_apply, sub_eq_add_neg, neg_add, neg_neg]]
  rfl

end

/-! ## Scalar marking -/

structure Mark (ζ ζ' : ℂ) (χ : (ZMod N)ˣ) (d : s.Q → ZMod N)
    (a a' : EndpointRoots s c i N) : Prop where
  old : a.Good ζ
  newStay : a'.Good ζ'
  gen : ζ' = ζ ^ χ.val.val
  r : ∀ j, a'.r j = ζ ^ (d j).val * a.r j
  w : ∀ e, a'.w e = a.w (s.relabel c i χ d e)

variable {ζ ζ' : ℂ} {χ : (ZMod N)ˣ} {a a' : EndpointRoots s c i N} {d : s.Q → ZMod N}

section
variable (h : Mark ζ ζ' χ d a a') (hζ : IsPrimitiveRoot ζ N)
include h hζ

omit [NeZero N] in
lemma Mark.r_N (j : s.Q) : a'.r j ^ N = a.r j ^ N := by
  rw [h.r, mul_pow, pow_right_comm ζ, hζ.pow_eq_one, one_pow, one_mul]

omit [NeZero N] in
lemma Mark.x : (a'.expand ζ').x = (a.expand ζ).x :=
  h.r_N hζ i

lemma Mark.expand_v (j : s.Q) :
    ((a'.expand ζ').v j).val = C (ζ ^ (d j).val) * ((a.expand ζ).v j).val := by
  apply h.newStay.v_eq
  · rw [map_mul, constantCoeff_C, h.old.v_cc, ← h.r]
  rw [mul_pow, ← map_pow, pow_right_comm ζ, hζ.pow_eq_one, one_pow, map_one, one_mul,
      h.old.v_expand_pow, h.r_N hζ]

lemma Mark.expand_w (e : s.Sheet c i (ZMod N)) :
    ((a'.expand ζ').w e).val = ((a.expand ζ).w (s.relabel c i χ d e)).val := by
  apply h.newStay.w_eq
  · rw [h.old.w_cc, h.w]
  obtain rfl := h.gen
  rw [h.old.w_expand_pow]
  exact congrArg (1 - ·)
    (relabel_mono hζ χ d e (v := fun j => ((a.expand ζ).v j).val)
      (v' := fun j => ((a'.expand _).v j).val) (h.expand_v hζ)).symm

lemma Mark.seriesFrame_relabel :
    (p (s.twist χ d)).pmat ℂ⟦X⟧ * seriesFrame p ζ (a.expand ζ) =
      seriesFrame p ζ' (a'.expand ζ') * (p (s.twist χ (d - Pi.single i (d i)))).pmat ℂ⟦X⟧ := by
  obtain rfl := h.gen
  rw [seriesFrame, frameMatrix_relabel p hζ, seriesFrame, h.expand_v hζ, funext (h.expand_w hζ)]
  rfl

end

lemma rootTransport_relabel (D : ℕ) (hζ : IsPrimitiveRoot ζ N)
    {b b' : EndpointRoots s c i N} {e : s.Q → ZMod N}
    (ha : Mark ζ ζ' χ d a a') (hb : Mark ζ ζ' χ e b b')
    (hde : ∀ j, j ≠ i → d j = e j) :
    rootTransport D p ζ' a' b' =
      permuteJets D (p (s.twist χ e)) * rootTransport D p ζ a b * (permuteJets D (p (s.twist χ d)))⁻¹ := by
  have hζ' : IsPrimitiveRoot ζ' N := ha.gen.symm ▸ powVal_primitive hζ χ
  have he : d - Pi.single i (d i) = e - Pi.single i (e i) := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, hde j hj]
  rw [_root_.eq_mul_inv_iff_mul_eq]
  symm
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, rootTransport_val _ _ hζ, rootTransport_val _ _ hζ']
  refine transitionMatrix_relabel _ _ hζ hζ' (ha.x hζ) (hb.x hζ) _ _ _ (ha.seriesFrame_relabel p hζ) ?_
  rw [he]
  exact hb.seriesFrame_relabel p hζ

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
