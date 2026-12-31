module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Panels
import OAI.NumberTheory.Langlands.BandMeasure
import OAI.NumberTheory.Langlands.PrismScore

/-!
# Bend integration and generation

Area discrepancy is additive on clean splits, and on shrinking
slope intervals it's small since a bend lies between two lamps
with nearby prices. Thus we get exact area by halving.
Likewise the gap to any upper bound of the generators vanishes,
giving the specialized lub property we need. Cluster equality
passes from lamps to bends by generating on paired tails.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber

open Real Set

variable {G L X : Type} [Lattice X] [Ranked X] [BT X] {o : X}
variable [CompleteLattice L] [Ranked L] [CutOK L] [RankCC X]
variable {P : PhaseData G} {B : ℝ} {x y : StepProfile G} {a b t H p M : ℝ}

namespace Imprint.Good

variable {R : Imprint G L o} (h : R.Good P B)
include h

lemma lamp_mono {T U} (hy : Fits P B y) (he : x ≤ y) (hT : 0 ≤ T) (hU : T ≤ U) :
    R.lamp x T ≤ R.lamp y U :=
  (R.sends_lamp _ _).mono (R.sends_lamp _ _) (h.cue_mono hy he hT hU)

lemma rk_lamp (hx : Fits P B x) {T} (hT : 0 ≤ T) :
    rk (R.lamp x T) = rk o + T * (x.mass / 2) :=
  R.prism.rk_needle (h.ramp hx) hT

lemma inter_lamp (hx : Fits P B x) {T} (hT : 0 ≤ T)
    (ht : t ∈ Icc (0 : ℝ) 1) (hH : T ≤ H) :
    area o (R.lamp x T ⊓ R.rect (x.scale t) H) =
      (t - t^2/2) * (T * x.mass) := by
  rw [area, sub_eq_iff_eq_add']
  exact R.prism.needle_area (h.ramp hx) hT ht hH

variable [Finite G]

section

variable (hp : 0 ≤ p) (hM : 0 ≤ M)
include hp hM

lemma inter_bend (hx : Fits P B x)
    (hs : x.support ≤ Band.Ico a b) (hab : a ≤ b)
    (ht : t ∈ Icc (0 : ℝ) 1) (hH : rate p M b ≤ H) :
    area o (R.bend x p M ⊓ R.rect (x.scale t) H) =
      (t - t^2/2) * (p * x.cost + M * x.mass) := by
  let f := t - t^2/2
  have hf : 0 ≤ f := by
    dsimp [f]
    nlinarith only [ht.1, ht.2]
  let D y := area o (R.bend y p M ⊓ R.rect (y.scale t) H) -
    f * (p * y.cost + M * y.mass)
  apply sub_eq_zero.mp
  change D x = 0
  refine abs_nonpos_iff.mp
    (no_excess h.valid hx hs hab (fun y => |D y|) (f*p) ?_ ?_)
  · intro y he c d hys _ hcd hb
    have hy := hx.mono he
    have hi := (rate_mono hp M hb).trans hH
    have lo := (rate_mono hp M hcd).trans hi
    have h₁ : f * (rate p M c * y.mass) ≤ area o (R.bend y p M ⊓ R.rect (y.scale t) H) :=
      (h.inter_lamp hy (rate_nonneg hp hM c) ht lo).ge.trans
        (area_mono o (inf_le_inf (h.bend_lower hp hM hy hys) le_rfl))
    have h₂ : area o (R.bend y p M ⊓ R.rect (y.scale t) H) ≤ f * (rate p M d * y.mass) :=
      (area_mono o (inf_le_inf (h.bend_upper hp hM hy hys) le_rfl)).trans
        (h.inter_lamp hy (rate_nonneg hp hM d) ht hi).le
    unfold rate at h₁ h₂
    apply abs_le.mpr
    dsimp only [D]
    constructor
    · linear_combination h₁ + f * p * (StepProfile.cost_le hys)
    · linear_combination h₂ + f * p * (StepProfile.le_cost hys)
  · intro y z he hd ha
    have k := h.area_join hp hM (hx.mono he)
      ((StepProfile.support_mono he).trans hs) hd ha ht hH
    have e : D (y ⊔ z) = D y + D z := by
      dsimp only [D]
      rw [k, StepProfile.mass_sup hd, StepProfile.cost_sup hd]
      ring
    rw [e]
    exact abs_add_le ..

lemma area_bend (hx : Fits P B x) :
    area o (R.bend x p M) = (p * x.cost + M * x.mass) / 2 := by
  obtain ⟨a, hs⟩ := hx.interval
  have hab : a ≤ a + P.L := le_add_of_nonneg_right (by linarith only [h.valid.L_bound])
  have k := h.inter_bend hp hM hx hs hab (t := 1) ⟨zero_le_one, le_rfl⟩ le_rfl
  rw [StepProfile.scale_one, inf_eq_left.mpr (h.bend_inside hp hM hx hs le_rfl)] at k
  rw [k]; ring

lemma mean_curve (hx : Fits P B x) :
    (R.curve x p M).mean = (p * x.cost + M * x.mass) / 2 := by
  rw [← (h.sends hp hM hx).rk_sub]
  exact h.area_bend hp hM hx

lemma bend_min (hx : Fits P B x)
    (hs : x.support ≤ Band.Ico a b) (hab : a ≤ b) {z : X}
    (k : ∀ s ∈ Icc a b, R.lamp (tail x s) (rate p M s) ≤ z) :
    R.bend x p M ≤ z := by
  refine gap_nonpos.mp
    (no_excess h.valid hx hs hab (fun y => gap (R.bend y p M) z) (p/2) ?_ ?_)
  · intro y he c d hys ha hcd hb
    have hy := hx.mono he
    have hy' : y ≤ tail x c := (tail_eq hys).ge.trans (tail_mono he c)
    have hall := (h.lamp_mono (hx.mono (tail_le x c)) hy'
      (rate_nonneg hp hM c) le_rfl).trans (k c ⟨ha,hcd.trans hb⟩)
    have hlo := h.bend_lower hp hM hy hys
    have hhi := h.bend_upper hp hM hy hys
    refine (gap_mono_left hhi z).trans ((gap_anti_right hall _).trans ?_)
    rw [gap, inf_eq_right.mpr (hlo.trans hhi), h.rk_lamp hy (rate_nonneg hp hM d),
      h.rk_lamp hy (rate_nonneg hp hM c)]
    unfold rate
    exact le_of_eq (by ring)
  · intro y w he _ ha
    rw [h.bend_join hp hM (hx.mono he) ha]
    have kg := gap_sup_add_gap_inf (R.bend y p M) (R.bend w p M) z z
    rw [sup_idem, inf_idem] at kg
    exact (le_add_of_nonneg_right (gap_nonneg ..)).trans kg

end

lemma cluster {j c} (hx : P.Cluster a j b c x y) (hb : b ≤ B) :
    R.bend x (b*c) 0 = R.bend y (b*c * exp (-(j * P.L))) 0 := by
  have hl := fits hx.left hb
  have hr := fits hx.right hb
  have hp := mul_nonneg hx.left.nonneg hx.nonneg
  have hq := mul_nonneg hp (exp_pos (-(j*P.L))).le
  have ha s : s ≤ s + P.L := le_add_of_nonneg_right (by linarith only [h.valid.L_bound])
  have e {s} (k : a ≤ s) :
      R.lamp (tail x s) (rate (b*c) 0 s) =
        R.lamp (tail y (s + j*P.L)) (rate (b*c * exp (-(j * P.L))) 0 (s + j*P.L)) := by
    rw [rate, rate, add_zero, add_zero, mul_assoc (b*c) (exp _), ← exp_add,
      show -(j*P.L) + (s + j*P.L) = s by ring]
    exact h.match_lamp (cluster_tail hx k) hb
  apply le_antisymm
  · apply h.bend_min hp le_rfl hl hx.left.interval (ha _)
    intro s hs
    rw [e hs.1]
    exact h.bend_gen hq le_rfl hr _
  · apply h.bend_min hq le_rfl hr hx.right.interval (ha _)
    intro s hs
    have e' := e (le_sub_iff_add_le.mpr hs.1)
    rw [sub_add_cancel] at e'
    rw [← e']
    exact h.bend_gen hp le_rfl hl _

end Imprint.Good

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber
