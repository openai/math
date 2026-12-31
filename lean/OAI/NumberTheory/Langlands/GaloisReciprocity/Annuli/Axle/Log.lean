module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc.Motion
public import OAI.ArithmeticGeometry.Langlands.FF.B.LogTeich
public import OAI.NumberTheory.Langlands.Tilt.Kummer
import OAI.ArithmeticGeometry.Langlands.FF.GaloisLog
import OAI.ArithmeticGeometry.Langlands.PadicBanachLog

/-!
# Two logarithms for annular rotation, on disc and annulus
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands OAI.RingTheory.Langlands FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle

open Spindle Paint Disc

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def bud : Fiber p := (Tilt.pFlat p).val

lemma bud_ne : bud p ≠ 0 := by
  apply norm_pos_iff.mp
  rw [show ‖bud p‖ = _ from Tilt.norm_pFlat p]
  exact inv_pos.mpr (zero_lt_one.trans (one_lt_p p))

def ratio (j : Stroke p) := j.sub (bud p) / bud p

@[simp] lemma ratio_one : ratio (1 : Stroke p) = 1 := div_self bud_ne

def Fleck (j : Stroke p) : Prop := ‖ratio j - 1‖<1

variable (p) in
lemma fleck : ∀ᶠ j in germ p, Fleck j := by
  obtain ⟨a, h, k⟩ := (gate (norm_pos_iff.mpr (bud_ne (p := p))) (Tilt.pFlat p)).exists
  filter_upwards [patch_mem a] with j e
  unfold Fleck ratio
  rw [div_sub_one bud_ne, norm_div, div_lt_one (norm_pos_iff.mpr bud_ne)]
  exact lt_of_le_of_lt (e _ h) k

lemma ratio_gstroke (g : Gp p) : ratio (gstroke g) = Tilt.epsPow p (Tilt.kummerP p g) :=
  (div_eq_iff bud_ne).mpr (Tilt.smul_pFlat g)

variable [Theory] {d e : Deck}

variable (d) in
def drift (j : Stroke p) : Bath p d := B.logTeich p _ (ratio j)

@[simp]
lemma drift_one : drift d (1 : Stroke p) = 0 := by simp [drift]

lemma drift_gstroke (g : Gp p) :
    drift d (gstroke g) = (Tilt.kummerP p g : ℚ_[p]) • t p (Cp p) _ := by
  rw [drift, ratio_gstroke]
  exact logTeich_epsPow _

lemma phi_drift {j : Stroke p} (e₀ : Fleck j)
    (l : Region.Fits ((p : ℝ) ^ (1 : ℤ)) d.region e.region) :
    B.phi p _ 1 l (drift d j) = p * drift e j := by
  rw [drift, B.phi_logTeich e₀, zpow_one, Algebra.smul_def, map_natCast]
  rfl

section Scent
variable [WittData]

lemma pour_drift {j : Stroke p} (e₀ : Fleck j) (l : e ≤ d) :
    pour l (drift d j) = drift e j := B.res_logTeich e₀

lemma fragrant : ∃ U ∈ germ p, Scent U (drift d) := by
  let f (j : Stroke p) := B.teich p d.region (ratio j)
  have hs : Scent Set.univ f := by
    apply Scent.congr ((scent_teich (d := d) (bud p)).mul
      (Scent.const (B.teich p _ (bud p)⁻¹)))
    intro j _
    dsimp only [f]
    rw [brush_teich, ratio, div_eq_mul_inv, B.teich_mul]

    all_goals exact fun h => (d.free h).elim
  obtain ⟨r, r0, r1⟩ := exists_between (zero_lt_one (α := ℝ))
  let U := {j | ‖f j - 1‖ ≤ r}
  have hu : U ∈ germ p := by
    have h := hs.tendsto univ_mem
    rw [show f 1 = 1 by simp [f]] at h
    filter_upwards [h.eventually (Metric.closedBall_mem_nhds _ r0)] with j e
    change ‖f j - 1‖ ≤ r
    exact (dist_eq_norm (f j) 1) ▸ (show dist (f j) 1 ≤ r from e)
  refine ⟨U, hu, Scent.limit fun ε ε0 => ?_⟩
  have b (n : ℕ) (j) (e : j ∈ U) : ‖pLogTerm (f j) n‖ ≤ ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) := by
    refine (norm_pLogTerm_le p _ _).trans ?_
    have : ‖f j - 1‖ ≤ r := e
    gcongr
  have ss := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖r‖<1 by rwa [Real.norm_of_nonneg r0.le])
  simp only [pow_one] at ss
  have t := tendstoUniformlyOn_tsum ((summable_nat_add_iff 1).mpr ss) b
  obtain ⟨s, g⟩ := (Metric.tendstoUniformlyOn_iff.mp t ε ε0).exists
  refine ⟨_, Scent.sum s ?_, fun j e => (dist_comm _ _).trans_le (g j e).le⟩
  intro n _
  simp_rw [pLogTerm_eq ℚ_[p], Algebra.smul_def]
  exact ((Scent.const _).mul (((Scent.const _).sub (hs.mono (Set.subset_univ U))).pow _)).neg

end Scent

variable (p) (a : ℕ)

def bulb := pp p (-1) • arrive p a (B.teich p _ (bud p))

def pole := pLog (bulb p a)

lemma bulb_sub : bulb p a - 1 = pp p (-1) • arrive p a (bar p) := by
  have v : pp p (-1) • (p : Pad p a) = 1 := by
    rw [Algebra.smul_def, ← map_natCast (algebraMap ℚ_[p] (Pad p a)) p, ← map_mul]
    rw [← show pp p 1 = p by simp [pp], pp_neg, inv_mul_cancel₀ (pp_ne _ _), map_one]
  rw [bar, xiP, map_sub, map_natCast, smul_sub, v]
  rfl

variable {p a} [Theta] [Divisors]

lemma bulb_close (ha : 0 < a) : ‖bulb p a - 1‖<1 := by
  rw [bulb_sub, norm_smul, pp_norm, norm_arrive_bar, ← pRad_add, ← pRad_zero p, pRad_lt_pRad, pRad_zero]
  push_cast
  linarith [show (0:ℝ) < a by exact_mod_cast ha]

lemma stir_pole (ha : 0 < a) {j : Stroke p} (f : Fleck j) (live : Live a j) (h : (1 : ℝ) ∈ d) :
    stir a j (pole p a) = lens p a h (drift d j) + pole p a := by
  let z := B.teich p d.region (ratio j)
  have zz : ‖z - 1‖<1 := B.norm_teich_sub_one_lt f
  have zz' : ‖lens p a h z - 1‖<1 := by
    simpa using (lens_bound p h a _).trans_lt zz
  have b : bulb p a = pp p (-1) • lens p a h (B.teich p d.region (bud p)) := by
    simp only [lens, AlgHom.comp_apply, focus_teich, bulb]
  have e : stir a j (bulb p a) = lens p a h z * bulb p a := by
    rw [b, map_smul, live.lens, brush_teich, mul_smul_comm, ← map_mul]
    dsimp only [z]
    rw [← B.teich_mul, ratio, div_mul_cancel₀ _ bud_ne]
    all_goals exact fun t => (d.free t).elim
  rw [pole, show drift d j = pLog z from rfl,
    map_pLog p _ _ (bulb_close ha), e, map_pLog p _ _ zz, pLog_mul p zz' (bulb_close ha)]
  · exact AddMonoidHomClass.continuous_of_bound _ 1 fun x => by
     simpa using lens_bound p h a x
  · exact AddMonoidHomClass.continuous_of_bound _ 1 fun x => by
     simpa using live.2 x

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle
