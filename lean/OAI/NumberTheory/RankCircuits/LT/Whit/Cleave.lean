module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Diamond
public import OAI.NumberTheory.RankCircuits.LT.Arch.Zenith

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace Verse
open Outer UpperHalfPlane CongruenceSubgroup
open scoped ModularForm Manifold Matrix

variable {S : Set Primes} {ω : (Ade ℚ)ˣ →* ℂ}
variable {t : Primes → ℂ} {f : GL2 (Ade ℚ) → ℂ}

abbrev hue (g : GL2 ℝ) : ℍ := toGL g • UpperHalfPlane.I

def shade (g : GL2 ℝ) :=
  (Real.sqrt (det g:ℝ) : ℂ) / denom (toGL g) UpperHalfPlane.I

def Shine (f : GL2 (Ade ℚ) → ℂ) (F : ℍ → ℂ) : Prop :=
  ∀ g : GL2 ℝ, 0 < (det g:ℝ) → f (crown g) = shade g * F (hue g)

private abbrev pane (z : ℍ) : GL2 ℝ := upper z.re * diagA (Units.mk0 _ z.im_pos.ne')

private lemma hue_pane (z) : hue (pane z) = z := by
  apply UpperHalfPlane.ext
  rw [hue, coe_smul_of_det_pos (by simp [pane, z.im_pos])]
  change ((pane z).a * Complex.I + (pane z).b)/((pane z).c * Complex.I + (pane z).d) = _
  simp [pane]
  rw [add_comm]
  exact Complex.re_add_im z

private abbrev repaint (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  GL2.map (Int.castRingHom ℝ) (ofSL γ)

private lemma Shine.framed {F} (h : Shine f F) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    f (crown (repaint γ * pane z)) =
      (Real.sqrt z.im : ℂ) * (F ∣[(1:ℤ)] γ) z := by
  have d : (det (repaint γ * pane z) : ℝ) = z.im := by simp [repaint, pane]
  have u : denom (toGL (pane z)) UpperHalfPlane.I = 1 := by
    change (pane z).c * Complex.I + (pane z).d = _
    simp [pane]
  have e : toGL (pane z) • UpperHalfPlane.I = z := hue_pane z
  rw [h _ (by rw [d]; exact z.im_pos), shade, d, hue, map_mul, mul_smul, e,
    ModularForm.SL_slash_apply, denom_cocycle_σ, e, u, mul_one, σ,
    ite_eq_left (by simp [pane, z.im_pos])]
  have : toGL (repaint γ) = (γ : GL (Fin 2) ℝ) := by
    apply toGL.symm.injective
    rw [MulEquiv.symm_apply_apply]
    rfl
  rw [this, zpow_neg, zpow_one, div_eq_mul_inv, mul_assoc, mul_comm _ (F _)]
  rfl

def Gleam (M : ℕ) (F : ℍ → ℂ) : Prop :=
  ∀ γ ∈ Gamma0 M, F ∣[(1:ℤ)] γ = tri (γ 1 1) • F

lemma Gleam.fixed {M F} (h : Gleam M F) (hd : 3 ∣ M) :
    ∀ γ ∈ (Gamma1 M : Subgroup (GL (Fin 2) ℝ)), F ∣[(1:ℤ)] γ = F := by
  rintro _ ⟨γ, hm, rfl⟩
  have d := ((Gamma1_mem ..).mp hm).2.1
  have one : (γ 1 1 : ZMod 3) = 1 := by
    simpa only [map_intCast, map_one] using congrArg (ZMod.castHom hd (ZMod 3)) d
  change F ∣[(1:ℤ)] γ = F
  rw [h γ (Gamma1_in_Gamma0 _ hm), one, map_one, one_smul]

private lemma Shine.zero {M F} (h : Shine f F) (bd : ∃ C, ∀ g, ‖f g‖ ≤ C)
    {c} (hc : IsCusp c (Gamma1 M)) : c.IsZeroAt F 1 := by
  obtain ⟨C, bd⟩ := bd
  rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono ?_)]
  · intro γ _
    refine squeeze_zero_norm (a := fun z => C / Real.sqrt z.im) ?_ ?_
    · intro z
      have p := Real.sqrt_pos.mpr z.im_pos
      rw [le_div_iff₀' p]
      simpa only [h.framed, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p] using bd (crown (repaint γ * pane z))
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_comap)
  · rintro _ ⟨γ, _, rfl⟩; exact ⟨γ, rfl⟩

lemma Royal.shines [Arch.Zenith] (h : Royal S ω t f) (stamp : Stamp S ω) (hs : S ∈ cofinite) :
    ∃ (M : ℕ) (F : CuspForm (Gamma1 M) 1), 0 < M ∧ 3 ∣ M ∧ Gleam M F ∧ Shine f F := by
  obtain ⟨M, pos, d, a⟩ := h.diamond stamp hs
  obtain ⟨F, hol, e⟩ := Arch.Zenith.rise zen f h.continuous h.bounded h.rational
    (by intro; rw [h.center, stamp.odd, neg_one_mul])
    (by intro z hz g; rw [h.center, stamp.zen_pos z hz, one_mul])
    (h.knob _) 1
  simp only [one_mul] at e
  have s : Shine f F := e
  have gl : Gleam M F := by
    intro γ hg
    funext z
    have c := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (Gamma0_mem.mp hg)
    have plain : f (crown (pane z)) = (Real.sqrt z.im : ℂ) * F z := by
      simpa only [repaint, map_one, one_mul, SlashAction.slash_one] using s.framed 1 z
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr z.im_pos).ne')
    rw [← s.framed, repaint, a _ (det_ofSL _) c, plain, mul_left_comm]
    rfl
  exact ⟨M, ⟨⟨F, gl.fixed d⟩, hol, s.zero h.bounded⟩, pos, d, gl, s⟩
