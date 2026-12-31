module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Edge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Cap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Swell
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Range
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Rectangle

/-!
# Pastel probes have finite rectangle prices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open GroupTheory.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Mode
variable (i : Mode L)

def pastel (z : ℂ) : Frame L := scalar.e + (z • i.e + star (z • i.e))

lemma pastel_apply (z x) : i.pastel z x = (↑(1 + 2 * (z * i.e x).re) : ℂ) := by
  change 1 + (z * i.e x + conj (z * i.e x)) = _
  apply Complex.ext <;> simp <;> ring

lemma pastel_light {z : ℂ} (h : 2 * ‖z‖ * i.peak ≤ 1) : Sunny (i.pastel z) := by
  intro x
  rw [pastel_apply]
  constructor
  swap; · rfl
  change 0 ≤ 1 + _
  have h1 := (abs_le.mp (Complex.abs_re_le_norm (z * i.e x))).1
  rw [norm_mul] at h1
  nlinarith [norm_nonneg z, i.norm_e x]

end Mode

lemma Oxide.palette (s : Oxide L) (hc : HasEnergyCap s.E) (i : Mode L) :
    ∃ d > (0:ℝ), ∃ B : ℝ≥0, ∀ z : ℂ, ‖z‖ ≤ d →
      Sunny (i.pastel z) ∧ s.price (chord (edge 1 1) (i.pastel z)) ≤ B := by
  let d := 1 / (4 * i.peak)
  have hp := i.peak_pos
  have dpos : 0 < d := by unfold d; positivity
  have bound (z : ℂ) (hz : ‖z‖ ≤ d) : 2 * ‖z‖ * i.peak < 1 := by
    have : ‖z‖ * (4 * i.peak) ≤ 1 := (le_div_iff₀ (by positivity)).mp hz
    linarith
  let f := Mode.scalar.idol (L := L)
  let b (z : ℂ) := f + (2*z) • i.idol
  have paleEq (z x) : (b z x).re = pale (i.pastel z) x := by
    change (1 + 2 * z * i.e x).re = (i.pastel z x).re
    rw [Mode.pastel_apply, mul_assoc]
    simp
  let K := b '' Metric.closedBall 0 d
  have k : IsCompact K := (isCompact_closedBall ..).image (by unfold b; fun_prop)
  have kp : ∀ g ∈ K, ∀ x, 0 < (g x).re := by
    rintro _ ⟨z,hz,rfl⟩ x
    rw [paleEq,pale_apply, Mode.pastel_apply,Complex.ofReal_re]
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (z * i.e x))).1
    rw [norm_mul] at h1
    nlinarith [norm_nonneg z, i.norm_e x,bound z (by simpa using hz)]
  obtain ⟨U,u,um⟩ := exists_fourierSpace i.idol_trig
  obtain ⟨V,v,vm⟩ := exists_fourierSpace (Mode.scalar.idol_trig (L := L))
  have kt : ∀ g ∈ K, g ∈ fourierSpace (U ∪ V) := by
    rintro _ ⟨z,-,rfl⟩
    exact Submodule.add_mem _ (fourierSpace_mono subset_union_right vm)
      (Submodule.smul_mem _ _ (fourierSpace_mono subset_union_left um))
  obtain ⟨B,bB⟩ := s.laws.exists_bound_rectangle hc 1 one_pos (u.union v) k kt kp
  refine ⟨d,dpos,B, fun z hz => ⟨i.pastel_light (bound z hz).le, ?_⟩⟩
  have eq : pale (chord (edge 1 1) (i.pastel z)) = rectangle 1 1 (b z) := by
    funext p
    rw [pale_edge, ← paleEq]; rfl
  rw [price,eq]
  exact bB _ ⟨z, by simpa, rfl⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
