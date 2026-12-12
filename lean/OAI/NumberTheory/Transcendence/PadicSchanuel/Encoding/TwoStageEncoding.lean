module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.PolylogShape
public import OAI.NumberTheory.Transcendence.PadicSchanuel.IntegralScale
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.DiskExcursions
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TorusSpecialization

/-!
# Two-stage encoding

The first stage activates the coordinates used in both test specializations.
The second stage can also activate the extra coordinates. The transition bounds
control the two stages simultaneously.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open Filter Polylogarithm Calibration

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {c : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet c z t tc L}

/-- Switching-on laws at junctions with more elementary codes.
The flag perturbation at a junction is tiny. -/
structure TransitionBounds {h : ℕ} {sel : Fin h → Fin n} (d : PolylogEncodingShape h sel)
    (code : Bool → d.shape.Code) (H : ℝ) (F : TorusCenters n) : Prop where
  first : ∀ arc, d.shape.Close H
    (d.shape.flag 0 (F.ℓ arc false false))
    (d.shape.flag (code false) (F.ℓ arc false false))
  second : d.shape.Close H
    (d.shape.flag (code false) (F.ℓ true true false))
    (d.shape.flag (code true) (F.ℓ true true false))

/-- The two-stage encoding uses the torus centers supplied by the preset. -/
structure TwoStageEncoding (B : Calibration.Base P) (d : PolylogEncodingShape P.h P.sel) where
  preset : Preset B
  /-- Codes. `false`: prefix; `true`: full. -/
  code : I → Bool → d.shape.Code
  /-- Exact slot-wise prefix law. -/
  first (i o r) : code i false o r = if d.extra r then 0 else code i true o r
  exp_ok (i full o r) : ∀ m ∈ (code i full o r).support, ExpOK (d.extra r) (c.k i) c.a m
  /-- Polynomial budget -/
  cap : ∃ C : ℕ, ∀ᶠ i in c.U, ∀ full, d.shape.CodeBounds (code i full) (c.k i ^ C)
  junction : ∀ᶠ i in c.U, ∀ s ∈ c.interval, ∀ σ u y,
    (preset.torusCenters i σ u y).RegularSplit (c.k i) c.a s →
      TransitionBounds d (code i) (c.k i ^ (1 + c.a / 16)) (preset.torusCenters i σ u y)

namespace TwoStageEncoding

variable {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel} (g : TwoStageEncoding B d)
variable {i : I} {o : d.O} {r : d.shape.In} {m : ThetaLimit n →₀ ℕ} {full : Bool}

lemma extra_le (hm : m ∈ (g.code i full o r).support) : d.extra r ≤ full := by
  cases full
  · by_cases hr : d.extra r = true
    · simp [g.first, hr] at hm
    · simp [Bool.eq_false_iff.mpr hr]
  · simp

lemma support_ok (hm : m ∈ d.shape.support (g.code i full)) :
    ∃ b ≤ full, ExpOK b (c.k i) c.a m := by
  obtain ⟨o, r, h⟩ := d.shape.mem_support.mp hm
  exact ⟨_, g.extra_le h, g.exp_ok _ _ _ _ _ h⟩

lemma fits (hm : m ∈ d.shape.support (g.code i full)) :
    Fits full (c.k i) c.a m := by
  obtain ⟨b, h, ok⟩ := g.support_ok hm
  rcases eq_or_ne b full with rfl | hne
  · exact ok.fits
  · obtain ⟨rfl, rfl⟩ : b = false ∧ full = true := by
      revert h hne
      cases b <;> cases full <;> decide
    exact ok.fits.arc (c.one_lt_k i).le (c.a_lt.le.trans (by norm_num))

lemma pos (hm : m ∈ d.shape.support (g.code i full)) :
    0 < m .u := by
  obtain ⟨_, _, ok⟩ := g.support_ok hm
  exact ok.pos

lemma prefix_ok (hm : m ∈ d.shape.support (g.code i false)) :
    ExpOK false (c.k i) c.a m := by
  obtain ⟨_ | _, h, ok⟩ := g.support_ok hm
  · exact ok
  · exact (not_le_of_gt (by decide) h).elim

lemma coeff_w (hr : d.extra r = false) (hw : m .w ≠ 0) :
    (g.code i full o r).coeff m = 0 := by
  by_contra h
  have h' := (g.exp_ok _ _ _ _ _ (MvPolynomial.mem_support_iff.mpr h)).independent
  rw [hr] at h'
  exact hw h'

end TwoStageEncoding

end OAI.NumberTheory.Transcendence.PadicSchanuel
