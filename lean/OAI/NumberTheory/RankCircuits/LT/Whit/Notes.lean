module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Cleave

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

private lemma hue_upper (x : ℝ) (g) :
    (hue (upper x * g) : ℂ) = hue g + (x : ℂ) := by
  rw [hue, map_mul, mul_smul, coe_smul_of_det_pos (by simp)]
  change ((upper x).a * (hue g : ℂ) + (upper x).b) / ((upper x).c * (hue g : ℂ) + (upper x).d) = _
  simp

private lemma shade_upper (x : ℝ) (g) : shade (upper x * g) = shade g := by
  have val (g : GL2 ℝ) : denom (toGL g) UpperHalfPlane.I = g.c * Complex.I + g.d := rfl
  rw [shade, shade, val, val]
  simp

def gleam (z : ℂ) := Complex.exp (2*Real.pi*Complex.I*z)

def key (F : ℍ → ℂ) (n : ℕ) := (qExpansion 1 F).coeff n

lemma strictPeriod (M : ℕ) : 1 ∈ Subgroup.strictPeriods (Gamma1 M : Subgroup (GL (Fin 2) ℝ)) := by
  simp only [strictPeriods_Gamma1]
  exact AddSubgroup.mem_zmultiples _

variable {M : ℕ} {F : CuspForm (Gamma1 M) 1}

private lemma played (F : CuspForm (Gamma1 M) 1) (z : ℍ) :
    HasSum (fun n => key F n * gleam (n * (z : ℂ))) (F z) := by
  have : Fact (IsCusp OnePoint.infty (Gamma1 M)) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods zero_lt_one (strictPeriod M)⟩
  convert hasSum_qExpansion zero_lt_one
    (SlashInvariantFormClass.periodic_comp_ofComplex F (strictPeriod M))
    F.holo' (ModularFormClass.bdd_at_infty F) z using 1
  funext n
  rw [smul_eq_mul, gleam, Function.Periodic.qParam, ← Complex.exp_nat_mul, key]
  push_cast
  ring_nf

namespace Royal
variable (h : Royal S ω t f) (s : Shine f F)
include h s

lemma record (a : ℚˣ) (g) (hg : 0 < (det g:ℝ)) :
    note f a (diagA (liftU a) * g) =
      ∑' n : ℕ, if a.val = n then shade g * (key F n * gleam (n * (hue g : ℂ))) else 0 := by
  rw [note_coeff h.continuous h.toSinger.root]
  rw [VoiceScale.series (by exact h.continuous.comp (by fun_prop)) (h.toSinger.root.periodic (crown g))
    Nat.cast (fun n => shade g * (key F n * gleam (n * (hue g : ℂ)))) ?_]
  · exact tsum_congr fun n => by split_ifs <;> rfl
  intro y
  obtain ⟨x, e⟩ := chime_full y
  rw [e, ← crown_upper, ← map_mul, s _ (by simpa), shade_upper]
  convert! (played F _).mul_left (shade g) using 1
  funext n
  rw [mode_chime, hue_upper, mul_assoc, mul_assoc, gleam, gleam, ← Complex.exp_add]
  ring_nf

lemma single (a : ℚˣ) (n : ℕ) (en : a.val = n) (g) (hg : 0 < (det g:ℝ)) :
    note f a (diagA (liftU a) * g) =
      shade g * (key F n * gleam (n * (hue g : ℂ))) := by
  rw [h.record s a g hg, en]
  simp

lemma first : key F 1 ≠ 0 := by
  obtain ⟨g, ne⟩ := h.audible
  rcases lt_or_gt_of_ne (det g).ne_zero with ng|pg
  · exfalso
    let y := (diagA (liftU (-1)))⁻¹ * g
    have p : 0 < (det y:ℝ) := by simpa [y, liftU]
    have z := h.record s (-1) y p
    rw [h.note_sign, mul_inv_cancel_left, note_one] at z
    apply ne
    rw [z]
    have no (n : ℕ) : (-1:ℚ) ≠ n := ((by norm_num : (-1:ℚ) < 0).trans_le (by positivity)).ne
    simp [no]
  have z := h.single s 1 1 (by simp) g pg
  intro e
  exact ne (by simpa [e, note_one] using z)

lemma solo (a : ℚˣ) (n : ℕ) (en : a.val = n) :
    (Real.sqrt (a.val : ℝ) : ℂ) * note f a 1 = key F n * gleam Complex.I := by
  have p : 0 < (a.val : ℝ) := by
    exact_mod_cast show (0 : ℚ) < a.val from lt_of_le_of_ne (by rw [en]; positivity) a.ne_zero.symm
  let g := diagA (liftU a)⁻¹
  have d : (det g:ℝ) = (a.val:ℝ)⁻¹ := by simp [g, liftU]
  have gp : 0 < (det g:ℝ) := by rw [d]; exact inv_pos.mpr p
  have w : (n:ℂ) * (hue g : ℂ) = Complex.I := by
    rw [hue, coe_smul_of_det_pos (by rw [det_toGL]; exact gp)]
    change (n:ℂ) * ((g.a*Complex.I+g.b)/(g.c*Complex.I+g.d)) = _
    rw [← Rat.cast_natCast, ← en]
    simp [g, liftU, -map_inv]
  have gl : denom (toGL g) UpperHalfPlane.I = 1 := by
    change g.c*Complex.I + g.d = _
    simp [g, -map_inv]
  rw [show 1 = diagA (liftU a) * g by simp [g], h.single s a n en g gp, w,
    shade, gl, d, div_one, Real.sqrt_inv, Complex.ofReal_inv, mul_inv_cancel_left₀]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr p).ne'
