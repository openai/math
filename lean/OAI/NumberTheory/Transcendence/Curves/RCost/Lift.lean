module

import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import OAI.NumberTheory.Transcendence.Curves.RCost.LiftKit
public import OAI.NumberTheory.Transcendence.Curves.RCost.LocalJet
public import OAI.NumberTheory.Transcendence.Curves.Taylor.FiberMap

/-!
# Small lifts over ℂ and at good nonarchimedean disks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Cover

variable {L : Line ℂ} {A : Cover L} {B R : ℝ} {z : ℂ}

local notation "ab" => NormedField.toAbsoluteValue ℂ

abbrev cw (L : Line ℂ) := L.d.natDegree + 3

structure ComplexDisk (A : Cover L) (B : ℝ) (z : ℂ) : Prop where
  one : 1 ≤ B
  large : 2 * (cw L : ℝ) * (A.deg + 1) ≤ B
  center : 1 + ‖z‖ ≤ B
  good : ∀ w, ‖w - z‖ < 4*B⁻¹ → L.d.eval w ≠ 0

namespace ComplexDisk

theorem make (A : Cover L) (hR : 1 ≤ R) (hz : ‖z‖ ≤ R)
    (hd : ∀ w, ‖w - z‖ < R⁻¹ → L.d.eval w ≠ 0) :
    ComplexDisk A (64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) * R) z := by
  have hl : 4 ≤ 64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) := by
    calc
      _ ≤ 64 * (L.d.natDegree + 2 : ℝ) * 1 := by linarith
      _ ≤ _ := by gcongr; linarith
  have hp : 0 < R := by linarith
  have hl' := mul_le_mul_of_nonneg_right hl hp.le
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hR)
    unfold cw
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro w hw
    refine hd _ (hw.trans_le ?_)
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity),
      ← div_eq_inv_mul, le_div_iff₀ hp]
    exact hl'

variable (h : ComplexDisk A B z)
include h

theorem pos : 0 < B := zero_lt_one.trans_le h.one

theorem good_small (w : ℂ) (hw : ‖w-z‖ < B⁻¹) : L.d.eval w ≠ 0 :=
  h.good w (hw.trans_le (le_mul_of_one_le_left (inv_nonneg.mpr h.pos.le) (by norm_num)))

theorem carry : Carry ab (cw L*(A.deg+1)) B := by
  refine ⟨h.one, Or.inr (le_trans ?_ h.large)⟩
  push_cast
  gcongr
  linarith

variable [SpectralKit] {n : ℕ} {f : A} {M : ℝ}

theorem window (hn : n < cw L) (hf : f ∈ A.W n)
    (hM : 0 ≤ M) (hs : ShortJet ab z (n+1) f M) :
    A.spectralAt (.id ℂ) z B⁻¹ f ≤ B*M := by
  have hp := h.pos
  have hw := SpectralKit.diskComplex A (.id ℂ) (by positivity) h.good
  rw [show 4 * B⁻¹ / 4 = B⁻¹ by ring] at hw
  refine (hw.window hf hM (fun p i hi => ?_)).trans ?_
  · exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ h.one))).trans (hs p i (by omega))
  · apply mul_le_mul_of_nonneg_right _ hM
    refine le_trans ?_ h.large
    have hi : (n:ℝ) + 1 ≤ cw L := by exact_mod_cast hn
    simpa only [mul_one] using mul_le_mul
      (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
      (show (1:ℝ) ≤ A.deg + 1 by linarith) zero_le_one (by positivity)

theorem spectral (hn : n < cw L) (hf : f ∈ A.W n)
    (hM : 0 ≤ M) (hs : ShortJet ab z (n+1) f M) :
    A.spectral (.id ℂ) f ≤ B^(cw L ^ 2)*M := by
  have hp := h.pos
  refine ((SpectralKit.complex A (.id ℂ)).compare (c := z) (r := B⁻¹) (s := B^2)
    hf (by positivity) (one_le_pow₀ h.one) ?_).trans ?_
  · intro w hw
    rw [sq, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
    exact (norm_sub_le ..).trans ((add_le_add_left (by simpa using hw) _).trans h.center)
  · calc
      _ ≤ (B*M)*(B^2)^n := mul_le_mul_of_nonneg_right (h.window hn hf hM hs) (by positivity)
      _ = B^(2*n+1)*M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h.one (by nlinarith)) hM

theorem growth (hn : n < cw L) (hf : f ∈ A.W n)
    (hM : 0 ≤ M) (hs : ShortJet ab z (n+1) f M) :
    ShortJet ab z (cw L) f (B^(cw L ^ 2)*M) := by
  have hp := h.pos
  intro p i hi
  have hh := ((SpectralKit.diskComplex A (.id ℂ) (by positivity)
    h.good_small).coeff_le hf.1 p i).trans (h.window hn hf hM hs)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    show (B*M)*B^i = B^(i+1)*M by ring] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.one (by nlinarith)) hM)

theorem toLocal (hF : Framed A) :
    Local ab A z (cw L) (B^(cw L ^ 2)) where
  ord := A.isSplitting (h.good_small z (by simpa using h.pos))
  frame := hF
  carry := h.carry.mono le_rfl (le_self_pow₀ h.one (by unfold cw; positivity))
  boundary := ⟨_, (boundary_of_disk
    (h.carry.mono (show cw L ≤ _ by rw [Nat.mul_add, Nat.mul_one]; omega) le_rfl)
    h.good_small).mono le_rfl (pow_le_pow_right₀ h.one (by unfold cw; nlinarith))⟩
  grow hn _ hf _ hM hs := h.growth hn hf hM hs

end ComplexDisk
end RCost
end OAI.NumberTheory.Transcendence.Curves

namespace OAI.NumberTheory.Transcendence.Curves.RCost

open Cover

variable {k : Type} [Field k] [IsAlgClosed k] {L : Line k} {A : Cover L}
variable {Ω : Type} [NontriviallyNormedField Ω] {ι : k →+* Ω} {c : k}

def abv (ι : k →+* Ω) : AbsoluteValue k ℝ :=
  (NormedField.toAbsoluteValue Ω).comp ι.injective

variable {l : ℕ} {M : ℝ}

theorem short_abv {f : A} :
    ShortJet (abv ι) c l f M ↔
      ∀ p : A.Fiber ι (ι c), ∀ i, i < l →
        ‖PowerSeries.coeff i (A.taylor p.1 f)‖ ≤ M := by
  change _ ↔ ∀ p : A.Fiber (ι.comp (.id k)) (ι c), ∀ i, i < l →
    ‖PowerSeries.coeff i (A.taylor p.1 f)‖ ≤ M
  rw [← (A.mapFiber ι).forall_congr_right]
  simp only [mapFiber_val, taylor_map, PowerSeries.coeff_map]
  rfl

variable [IsUltrametricDist Ω]

structure UnitDisk (A : Cover L) (ι : k →+* Ω) (c : k) : Prop where
  center : ‖ι c‖ ≤ 1
  good : ∀ w, ‖w - ι c‖ < 1 → L.d.eval₂ ι w ≠ 0
  bounds : A.DiskBounds ι (ι c) 1 1 1 (fun _ => 1)

omit [IsAlgClosed k] in
theorem carry_ultra (ι : k →+* Ω) (l : ℕ) :
    Carry (abv ι) l 1 := by
  refine ⟨le_rfl, Or.inl (fun x y => ?_)⟩
  change ‖ι (x+y)‖ ≤ _
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max ..

namespace UnitDisk
variable (h : UnitDisk A ι c) {n : ℕ} {f : A}
include h

omit [IsAlgClosed k] [IsUltrametricDist Ω] in
theorem ok (a : k) (ha : abv ι (a-c) < 1) : L.d.eval a ≠ 0 := by
  have hg := h.good (ι a) (by rw [← map_sub]; exact ha)
  rwa [Polynomial.eval₂_at_apply, map_ne_zero_iff ι ι.injective] at hg

omit [IsUltrametricDist Ω] in
theorem spectralAt (hf : f ∈ A.W n) (hM : 0 ≤ M)
    (hs : ShortJet (abv ι) c (n+1) f M) :
    A.spectralAt ι (ι c) 1 f ≤ M := by
  simpa only [one_mul] using h.bounds.window hf hM
    (fun p i hi => by simpa using short_abv.mp hs p i (by omega))

theorem spectral (hf : f ∈ A.W n) (hM : 0 ≤ M)
    (hs : ShortJet (abv ι) c (n+1) f M) :
    A.spectral ι f ≤ M := by
  refine spectral_le hM (fun p hp => le_trans (le_spectralAt hf.1 p ?_) (h.spectralAt hf hM hs))
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hp (by simpa using h.center))

theorem toLocal (hF : Framed A) (l : ℕ) :
    Local (abv ι) A c l 1 where
  ord := A.isSplitting (h.ok c (by simp))
  frame := hF
  carry := carry_ultra ..
  boundary := ⟨_, (boundary_of_disk (carry_ultra ι l)
    (by simpa only [inv_one] using h.ok)).mono le_rfl (by simp)⟩
  grow := by
    intro n _ f hf M hM hs
    refine short_abv.mpr (fun p i _ => ?_)
    simpa using (h.bounds.coeff_le hf.1 p i).trans (h.spectralAt hf hM hs)

end UnitDisk
end OAI.NumberTheory.Transcendence.Curves.RCost

namespace OAI.NumberTheory.Transcendence.Curves.RCost
open Cover

theorem liftKit [SpectralKit] (framed : ∀ {k : Type} [Field k] [CharZero k]
    {L : Line k} (A : Cover L), Framed A) :
    LiftKit where
  complex {L} A {R} hR {z} hz hd y hy := by
    let B := 64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) * R
    have h : ComplexDisk A B z := .make A hR hz hd
    obtain ⟨x, hx, he, hs⟩ := (h.toLocal (framed A)).lift (j := 1)
      (by unfold cw D; omega) le_rfl (fun i => y i.1) zero_le_one (fun i => hy _)
    simp only [Nat.cast_one] at hx
    refine ⟨x, hx, fun p => ?_, ?_⟩
    · exact (A.coeff_zero_taylor p.1 x).symm.trans (congrFun he (p,0))
    · have hx' : x ∈ A.W (D L) := by simpa [D]
      have hn : D L < cw L := by unfold D cw; omega
      have hp := h.pos
      refine (h.spectral hn hx' ?_ (hs.mono hn le_rfl)).trans ?_
      · positivity
      · change _ ≤ B^(64 * cw L ^ 2)
        rw [mul_one, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ h.one (by omega)
  finite {k} _ _ _ {Ω} _ _ _ {L} A ι {g} hg hu {c} hc hd j y hy := by
    have h : UnitDisk A ι c :=
      ⟨hc, hd, by simpa [hu] using SpectralKit.diskFinite A ι hg zero_lt_one hd⟩
    obtain ⟨x, hx, he, hs⟩ := (h.toLocal (framed A) (j + D L + 1)).lift
      (Nat.lt_succ_self (j + D L)) le_rfl y zero_le_one hy
    refine ⟨x, hx, he, ?_⟩
    apply h.spectral (n := L.d.natDegree + j) (by simpa) zero_le_one
    exact hs.mono (by unfold D; omega) (by simp)

end OAI.NumberTheory.Transcendence.Curves.RCost
