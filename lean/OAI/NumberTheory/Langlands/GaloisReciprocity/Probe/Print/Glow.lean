module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Dyad
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Color
import OAI.NumberTheory.Langlands.Reel.Tint

/-!
# Hermitian glow on a reel

At inverse color g the cold column is aligned with `column l (m.plus g)`, and
the hot row with the adjoint of the opposite column. Thus the glow has
positive sign on the hot direction, negative on the cold one.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print

open Probability.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} {D : Hub}
    {X : Print K d D} {P : d.I ⊕ d.J → Param (galMask K S)} {w : d.Wire D.K}
    {m : Modulation S}

open LinearAlgebra.Langlands.MatrixTape ProbeData
open scoped RealInnerProductSpace

variable (X)

def prism (l : X.C.base.G) : Blocks d.size ℂ :=
  fun i => (X.τ i).T (l⁻¹)

def column (l : X.C.base.G) : Bool → Shape d.size → ℂ :=
  d.hue (X.color l) (X.prism l)

variable (m)

def glow (l : X.C.base.G) : Herm (Shape d.size) :=
  (m.b (X.color l) / Real.sqrt 2) • polar (X.column l)

/-- Glow with pulse applied. -/
def lit (z : TimeGroup X.C.base.G) :=
  m.a z.1.toAdd • X.glow m z.2

def temperature (z : TimeGroup X.C.base.G) :=
  m.a z.1.toAdd * |m.b (X.color z.2)| / Real.sqrt 2

lemma lit_eq (z : TimeGroup X.C.base.G) :
    let p := m.plus (X.color z.2)
    X.lit m z =
      X.temperature m z • (dyad (X.column z.2 (!p)) - dyad (X.column z.2 p)) := by
  simp only [Modulation.plus, lit, glow, polar, temperature, mul_div_assoc, mul_smul]
  rcases lt_or_ge (m.b (X.color z.2)) 0 with h|h
  · simp [h, abs_of_neg h, neg_div]
    rw [← smul_neg, ← smul_neg, neg_sub]
  · simp [not_lt.mpr h, abs_of_nonneg h]

variable {X m}

lemma temperature_nonneg (X : Print K d D) (hm : m.Basic) (z) :
    0 ≤ X.temperature m z :=
  div_nonneg (mul_nonneg (hm.nonneg _) (abs_nonneg _)) (Real.sqrt_nonneg _)

namespace Sound

open Analysis.Langlands

variable (h : X.Sound P w m)
include h

lemma column_dot (hd : d.Basic) {l} (hl : X.C.paint l = 1) (p q) :
    star (X.column l p) ⬝ᵥ X.column l q = if p = q then 1 else 0 :=
  hue_pair hd _ (fun i => ((h.tint i).unitary (by rw [map_inv, hl, inv_one])).2) p q

lemma glow_norm (hd : d.Basic) {l} (hl : X.C.paint l = 1) :
    ‖X.glow m l‖ = |m.b (X.color l)| := by
  rw [glow, norm_smul, norm_polar (h.column_dot hd hl), Real.norm_eq_abs, abs_div,
    abs_of_pos (Real.sqrt_pos_of_pos (by norm_num)), div_mul_cancel₀ _ (by positivity)]

lemma lit_norm (hd : d.Basic) (hm : m.Basic)
    {z : TimeGroup X.C.base.G} (hz : X.C.paint z.2 = 1) :
    ‖X.lit m z‖ = X.temperature m z * Real.sqrt 2 := by
  rw [lit, norm_smul, h.glow_norm hd hz, Real.norm_eq_abs, abs_of_nonneg (hm.nonneg _),
    temperature, div_mul_cancel₀ _ (by positivity)]

lemma glow_off {l} (hl : X.C.paint l ≠ 1) : X.glow m l = 0 := by
  have hl' : X.C.paint l⁻¹ ≠ 1 := by simpa
  have hz p : X.column l p = 0 := by
    funext ⟨i,j,k⟩
    simp [column, hue, prism, (h.tint i).T_zero hl']
  simp [glow, polar, hz]

lemma lit_off {z : TimeGroup X.C.base.G} (hz : X.C.paint z.2 ≠ 1) :
    X.lit m z = 0 := by rw [lit, h.glow_off hz, smul_zero]

lemma tuned_column (p i) : Age.Tuned (fun l => X.column l p i) :=
  (Age.Tuned.locallyConstant (h.lc_color.comp (fun g => d.wave p g i.1))).mul
    ((h.tint i.1).tuned_inv i.2.1 i.2.2)

lemma tuned_glow (v) : Age.Tuned (fun l => ⟪v, X.glow m l⟫) := by
  simp only [glow, real_inner_smul_right]
  exact (Age.Tuned.locallyConstant (h.lc_color.comp (fun g => m.b g / Real.sqrt 2))).mul
    (tuned_inner_polar h.tuned_column v)

end Sound
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print
