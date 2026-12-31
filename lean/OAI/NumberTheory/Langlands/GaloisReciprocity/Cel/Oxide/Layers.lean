module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Pastel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Oxide.Carton
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pulse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraKernel

/-!
# Packing rotated pastel probes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Oxide

variable (s : Oxide L)


def pad (x : ℝ) (f : Frame L) := shift (-x) (chord (edge 1 1) f)

lemma pad_apply (x f) (p : TimeGroup L.G) :
    pad x f p = pulse 1 1 (x + p.1.toAdd) * f p.2 := by
  simp [pad,shift_apply,chord_apply,edge_apply,jump]

lemma pad_low (x f) (p : TimeGroup L.G) (h : pad x f p ≠ 0) :
    x + p.1.toAdd ∈ Icc (0:ℝ) 1 := by
  by_contra h'
  simp [pad_apply,pulse,h'] at h

lemma apart_pad {x y} (hd : 1 < |x-y|) (f g : Frame L) : Apart (pad x f) (pad y g) := by
  intro p
  by_contra h
  obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp h
  obtain ⟨a,b⟩ := pad_low _ _ _ hf
  obtain ⟨c,d⟩ := pad_low _ _ _ hg
  exact hd.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)

def stack (i : Mode L) := pulseK s.S i.offset (s.coeff i) 1 1

lemma tune_pad (x y) (i : Mode L) :
    tune (pad x i.e) (pad y i.e) =
      fun t => (i.peak : ℂ) * pulseCorr 1 1 (x-y-t) := by
  funext t
  rw [tune_eq, ← pulseCorr_neg,pulseCorr,
    ← integral_add_left_eq_self (μ := volume) (fun t' : ℝ => pulse 1 1 t' * _) x,
    ← integral_complex_ofReal, ← integral_const_mul]
  simp only [pad,slice_shift,chord_slice,edge_apply,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,inner_self_eq_norm_sq_to_K]
  congr 1
  funext r
  simp
  rw [← i.norm_e_sq, Complex.ofReal_pow]
  ring_nf

lemma pad_cross (i : Mode L) (x y) :
    s.cross (pad x i.e) (pad y i.e) = i.peak * s.stack i (x-y) := by
  have h : i.cut (pad y i.e) = pad y i.e := by
    simp [pad,Mode.cut_shift,Mode.cut_chord]
  rw [← h,s.tune_kernel,h,tune_pad,timeKernel_const_mul]
  rfl

lemma pad_pastel (i : Mode L) (x z w) :
    pad x (i.pastel (z*w)) = pad x Mode.scalar.e +
      (z • (w • pad x i.e) + star (z • (w • pad x i.e))) := by
  ext p : 1
  simp [pad_apply, Mode.pastel]
  ring

open _root_.Complex (exp I)

def tint (d ξ x : ℝ) := d * exp (I * ξ * x)

lemma tint_pair (i : Mode L) (d ξ x y) :
    (s.cross (tint d ξ x • pad x i.e) (tint d ξ y • pad y i.e)).re =
      (d^2 * i.peak) * (exp (-I * ξ * ↑(x-y)) * s.stack i (x-y)).re := by
  rw [← Complex.re_ofReal_mul]
  congr 1
  rw [cross_smul_left,cross_smul,pad_cross]
  simp only [tint,map_mul,Complex.conj_ofReal, ← Complex.exp_conj,Complex.conj_I]
  push_cast
  rw [show -I * ξ * (↑x - ↑y) = -I * ξ * x + I * ξ * y by ring, Complex.exp_add]
  ring

lemma layers (i : Mode L) {d} (hd : 0 ≤ d) {B : ℝ≥0}
    (hb : ∀ z : ℂ, ‖z‖ ≤ d →
      Sunny (i.pastel z) ∧ s.price (chord (edge 1 1) (i.pastel z)) ≤ B) :
    ∃ C, ∀ ξ : ℝ, PackedAt 1 C (fun x => (s.stack .scalar x).re +
      (2 * (d^2 * i.peak)) * (exp (-I * ξ * x) * s.stack i x).re) := by
  let D := (s.stack .scalar 0).re + (2 * (d^2 * i.peak)) * (s.stack i 0).re
  refine ⟨2 * B - D, ?_⟩
  intro ξ n x c hc sep
  let w j := tint d ξ (x j)
  have key := s.carton_spin (c := c) (B := B)
    (fun j => pad (x j) Mode.scalar.e) (fun j => w j • pad (x j) i.e) (by
      intro z hz
      dsimp only
      simp only [← pad_pastel]
      have h j := hb (z * w j) (by simp [w,tint,hz,abs_of_nonneg hd,Complex.norm_exp])
      have hf j := (sunny_edge 1 1).chord (h j).1
      apply s.carton hc (fun j => (hf j).shift _)
      · intro j
        rw [s.price_shift (hf j)]
        exact (h j).2
      · exact fun j k ne => apart_pad (sep j k ne) _ _)
  simp only [w, s.tint_pair,s.pad_cross, show Mode.scalar.peak (L := L) = 1 by rfl,
    Complex.ofReal_one, one_mul,
    ← mul_assoc (2:ℝ) (d^2 * i.peak)] at key
  exact key.bound (by simp [D])

lemma packed [Primer] (i : Mode L) :
    ScalarPacked s.S 1 1 ∧ MixedPacked s.S i.offset (s.coeff i) 1 1 := by
  obtain ⟨d,hd,B,hb⟩ := s.palette s.cap i
  have hp := i.peak_pos
  refine ⟨?_, _, ?_, s.layers i hd.le hb⟩
  · obtain ⟨C,h⟩ := s.layers i le_rfl (fun z hz => hb z (hz.trans hd.le))
    have k := h 0
    simp at k
    exact ⟨C,k⟩
  · positivity

end Oxide

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
