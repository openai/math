module

public import OAI.NumberTheory.Langlands.LatticeModifications.Jasper.Booth.Stride
import OAI.AlgebraicGeometry.Langlands.Berk.Levels
import OAI.AlgebraicGeometry.Langlands.Berk.BoxCurve
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.NumberTheory.Langlands.BLine.BoxBasic

/-!
# Annulus and two-branch chords
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Jasper

set_option autoImplicit false

open Wall Shape Profile _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {A : Type} [CommRing A]

namespace Booth

open AlgebraicGeometry.Langlands

variable (m : Booth S F A)


open Real IsUltrametricDist

section
variable {K : Type} [NormedField K] [IsUltrametricDist K]
    {p q z : K} {T : ℝ}

private lemma far (hz : 1 < ‖z‖) (hp : ‖p‖ = 1) : ‖z-p‖ = ‖z‖ := by
  rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm]
  · exact max_eq_left (by rw [norm_neg, hp]; exact hz.le)
  · rw [norm_neg, hp]; exact hz.ne'

private lemma max_twin (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (z : K) :
    max 1 ‖(z-p)*(z-q)‖ = max 1 (‖z‖^2) := by
  rw [norm_mul]
  rcases lt_or_ge 1 ‖z‖ with hz|hz
  · rw [far hz hp, far hz hq, sq]
  · have h : ‖z-p‖*‖z-q‖ ≤ 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) (usub hz hp.le)).trans (usub hz hq.le)
    rw [max_eq_left h, max_eq_left (pow_le_one₀ (norm_nonneg _) hz)]

private lemma inner_twin (pq : ‖p-q‖ = 1) (h : ‖(z-p)*(z-q)‖ = T) :
    ‖z-p‖ ≤ T ∨ ‖z-q‖ ≤ T := by
  rw [← h, norm_mul]
  have : 1 ≤ max ‖z-q‖ ‖z-p‖ := by
    rw [← pq, show p-q = z-q-(z-p) by ring]
    exact usub (le_max_left ..) (le_max_right ..)
  exact (le_max_iff.mp this).imp (le_mul_of_one_le_right (norm_nonneg _)) (le_mul_of_one_le_left (norm_nonneg _))

end

section
variable {a b t : ℝ}

private lemma twin_le (ht : 0 < t) (h : max 1 b = max 1 (a^2)) (hb : b ≤ exp (2*t)) :
    a ≤ exp t := by
  have hh : a^2 ≤ exp (2*t) :=
    (le_max_right ..).trans (h.ge.trans (max_le (one_le_exp_iff.mpr (by positivity)) hb))
  rw [two_mul, exp_add, ← sq] at hh
  exact le_of_sq_le_sq hh (exp_pos _).le

private lemma twin_eq (ht : 0 < t) (ha : 0 ≤ a)
    (h : max 1 b = max 1 (a^2)) (hb : b = exp (2*t)) :
    a = exp t := by
  refine le_antisymm (twin_le ht h hb.le) (le_of_sq_le_sq ?_ ha)
  have h' : exp (2*t) ≤ max 1 (a^2) := hb.ge.trans ((le_max_right ..).trans h.le)
  have hh := (le_max_iff.mp h').resolve_left
    (not_le.mpr (one_lt_exp_iff.mpr (by positivity)))
  rwa [sq, ← exp_add, ← two_mul]

end

open Berk

variable {m} {t s : ℝ}

private lemma Tick.out (h : m.Tick t) : ∃ x : F.K, ‖x‖ = exp t := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x⁻¹, by rw [norm_inv, hx, exp_neg, inv_inv]⟩

private lemma screen (ht : 0 < t) (tt : m.Tick t) {z : F.K} (hz : ‖z‖ ≤ 1) :
    ∃ (D : AffinoidAlg F.K) (Z : D) (w : D →ₐ[F.K] F.K), Nontrivial D ∧ IsCurve D ∧
      (∀ y : D →ₐ[F.K] F.K, ‖y Z‖ ≤ exp (2*t)) ∧ w Z = z ∧
      ∀ x : Berk D, x Z ≤ exp t → x ∈ inner F.K D := by
  let d : BLine.Disk F.K := ⟨0, _, exp_pos _, tt.double.out⟩
  obtain ⟨D, Z, h, curve⟩ := exists_box_curve d.box
  have key : Set.range (fun y : D →ₐ[F.K] F.K => y Z) = {a | ‖a‖ ≤ exp (2*t)} := by
    rw [h.classic, d.box_set]
    simp [BLine.Disk.closed, d, BLine.pt_apply]
  obtain ⟨w, hw⟩ := key.ge (show ‖z‖ ≤ exp (2*t) from hz.trans (one_le_exp_iff.mpr (by positivity)))
  refine ⟨D, Z, w, w.domain_nontrivial, curve, fun y => key.le ⟨y, rfl⟩, hw, fun x hx => ?_⟩
  apply h.mem_inner
  rw [d.box_set]
  have ho : IsOpen d.opened := isOpen_lt (BLine.continuous_eval _) continuous_const
  refine interior_maximal (fun a hlt => (show a d.c < d.r from hlt).le) ho ?_
  change x (Z - algebraMap F.K D 0) < exp (2*t)
  rw [map_zero, sub_zero]
  exact hx.trans_lt (exp_lt_exp.mpr (by linarith))

private lemma bound {D : AffinoidAlg F.K} {f : (D →ₐ[F.K] F.K) → ℝ}
    {lo hi e : ℝ} (af : Sampling.AW (inner F.K D) e f)
    (Y : D) (w : D →ₐ[F.K] F.K)
    (ht : 0 < t) (hs : 0 < s) (tt : m.Tick t) (ts : m.Tick s)
    (body : ∀ x : Berk D, x Y ≤ exp t → x ∈ inner F.K D)
    (core : ‖w Y‖ = 1)
    (outf : ∀ z : D →ₐ[F.K] F.K, ‖z Y‖ = exp t → lo ≤ f z)
    (innf : ∀ z : D →ₐ[F.K] F.K, ‖z Y‖ = exp (-s) → hi ≤ f z) :
    lo*s + hi*t ≤ (f w + 2*e)*(s+t) := by
  obtain ⟨g, gp, close⟩ := af
  let d := (hi-lo)/(s+t)
  have hd : d*(s+t) = hi-lo := div_mul_cancel₀ _ (by positivity)
  let c := e - hi + d*s
  have gp' : WPSHOn {x : Berk D | x Y ∈ Set.Icc (exp (-s)) (exp t)} (-g) :=
    gp.mono fun x hx => body x hx.2
  have rim (z : D →ₐ[F.K] F.K) (hz : ‖z Y‖ = exp (-s) ∨ ‖z Y‖ = exp t) :
      (-g) z ≤ c + d * log ‖z Y‖ := by
    have hz' := (abs_le.mp (close z)).2
    rw [Pi.neg_apply]
    unfold c
    rcases hz with hz|hz <;> rw [hz, log_exp]
    · linarith [innf z hz]
    · linarith [outf z hz]
  have hc := gp'.annulus (exp_pos _) ts tt.out rim w (by
    rw [core]; exact ⟨exp_le_one_iff.mpr (neg_nonpos.mpr hs.le), one_le_exp_iff.mpr ht.le⟩)
  rw [core, log_one, mul_zero, add_zero, Pi.neg_apply] at hc
  calc
    _ = (-c+e)*(s+t) := by unfold c; linear_combination s * hd
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (close w)).1]) (by positivity)

variable (m)

/-- One-rail and two-rail echoes. The star estimate (branching into two payment
sets with simultaneous lower bounds) needs no tree formalization: use the
product of the two rail coordinates to read off the weights. -/
lemma echo {u κ L M cap} (hcap : 0 < cap) (lift : m.Relay u κ L M cap) :
    m.Resonant u κ L M cap where
  chord hd ht hs tt ts hr low fit outer inner v at_w := by
    obtain ⟨D,Z,w,ne,curve,ringed,hw,body⟩ := screen ht tt (z := 1) norm_one.le
    obtain ⟨f, af, eq, step⟩ := lift.lift curve hr low hd fit Z ringed w (v := v) (by
      rwa [hw, ray_one])
    rw [← eq]
    exact bound af Z w ht hs tt ts body (by rw [hw, norm_one])
      (fun z hz => outer _ hz (step z)) (fun z hz => inner _ hz (step z))
  star {δ lo hi a b} hd fit {p q} hp hq pq outer inner_ v at_w := by
    have ht := m.P_pos
    obtain ⟨D,Z,w,ne,curve,ringed,hw,body⟩ := screen ht m.tick (z := 0) (by simp)
    obtain ⟨f, af, eq, step⟩ := lift.lift curve le_rfl (by simpa using hcap.le) hd fit Z ringed w
      (v := v) (by simpa [hw] using at_w)
    let Y := (Z - algebraMap F.K D p) * (Z - algebraMap F.K D q)
    have ez (z : D →ₐ[F.K] F.K) : z Y = (z Z - p) * (z Z - q) := by simp [Y]
    have ex (x : Berk D) : max 1 (x Y) = max 1 ((x Z)^2) := by
      refine (denseRange_pt (K := F.K)).induction_on x
        (isClosed_eq (continuous_const.max (Berk.continuous_eval _))
          (continuous_const.max ((Berk.continuous_eval _).pow 2))) ?_
      intro z
      rw [pt_apply, pt_apply, ez]
      exact max_twin hp hq _
    have hb : lo*m.P + hi*(2*m.P) ≤ (f w + 2*(κ*(L*0)))*(m.P+2*m.P) := by
      apply bound af Y w (by positivity) ht m.tick.double m.tick
      · exact fun x h => body _ (twin_le ht (ex x) h)
      · simp [ez, hw, norm_mul, hp, hq]
      · intro z hz
        rw [ez] at hz
        exact outer _ (twin_eq ht (norm_nonneg _) (max_twin hp hq _) hz) (step z)
      · intro z hz
        rw [ez] at hz
        exact inner_ _ (inner_twin pq hz) (step z)
    apply le_of_mul_le_mul_right _ ht
    rw [← eq]
    linarith only [hb]

end Booth
end OAI.NumberTheory.Langlands.LatticeModifications.Jasper
