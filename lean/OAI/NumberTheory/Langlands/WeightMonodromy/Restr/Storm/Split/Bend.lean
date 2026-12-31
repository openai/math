module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Imprint.Good.Bend
import all OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Petals

/-!
# Retaining child ramps

Intermediate bend geometry for the proof of the wild-contact sharp loss.
Two tools:

* If in a given profile a child uses only fraction `u` of the order,
  its bend at price multiplier `u*p` (or higher) translates up
  to cover the whole bend at `p`, for a translation cost proportional
  to the sibling fraction `1-u`.
* At adequate depth, a spanning argument with **raised** bend.

The imprint formalism gives bend area formulas, and also generation
by rectangles on *tails* (slope restricted from below),
so we can prove a sharp translation bound without first interpolating
a full continuum of variable scores.

Proof-only access to the helpers `shifted`, `raised` in the
already-landed Petals without modifying it or exporting those details.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Split

open Packet Chamber Real Set

section

variable {G L X : Type} [Lattice X] [Ranked X] [BT X] {o : X}
  [CompleteLattice L] [Ranked L] [CutOK L] [RankCC X] [Finite G]
  {P : PhaseData G} {R : Imprint G L o}
  {x : StepProfile G} {B l r p q t u h : ℝ}

lemma cover (g : R.Good P B) (hx : Chamber.Fits P B x)
    (hlr : l ≤ r) (hs : x.support ≤ Band.Ico l r)
    (hp : 0 ≤ p) (hu : u ∈ Icc (0:ℝ) 1) (hq : u*p ≤ q) :
    R.bend x p 0 ≤ shift (R.bend (x.scale u) q 0) ((1-u) * p * exp r) := by
  let y := x.scale u
  change _ ≤ shift (R.bend y q 0) _
  have hy := hx.mono (scale_le _ hu.2)
  have hq0 := (mul_nonneg hu.1 hp).trans hq
  apply g.bend_min hp le_rfl hx hs hlr
  intro s s_ok
  apply R.prism.needle_min (g.ramp (hx.mono (tail_le _ _))) (rate_nonneg hp le_rfl s)
  intro v hv
  change R.rect ((tail x s).scale v) _ ≤ _
  have mu := sub_nonneg.mpr hu.2
  have cost := mul_le_mul_of_nonneg_left (exp_le_exp.mpr s_ok.2) (mul_nonneg mu hp)
  rcases le_or_gt u v with huv|huv
  · exact (R.cap _ (mul_nonneg (rate_nonneg hp le_rfl s) (sub_nonneg.mpr hv.2))).trans
      (shift_mono (g.bend_floor hq0 le_rfl hy) (by
        unfold rate
        linear_combination cost + p * exp s * huv))
  have pos := hv.1.trans_lt huv
  let t := v/u
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hv.1 hu.1, (div_le_one pos).mpr huv.le⟩
  have tv : t*u = v := div_mul_cancel₀ _ pos.ne'
  have prefix_eq : (tail y s).scale t = (tail x s).scale v := by
    ext s' i
    simp only [StepProfile.scale_apply, y, tail_apply, max_eq_left hu.1, max_eq_left ht.1,
      max_eq_left hv.1]
    split
    · rw [← mul_assoc, tv]
    · simp
  rw [← prefix_eq, le_shift_iff]
  have shade : R.rect ((tail y s).scale t) _ ≤ R.bend y q 0 :=
    (R.prism.shade_le (g.ramp (hy.mono (tail_le _ s))) (rate_nonneg hq0 le_rfl s) ht).trans
      (g.bend_gen hq0 le_rfl hy s)
  refine (R.shifted _ (neg_nonpos.mpr (by positivity)) ?_).trans shade
  unfold rate
  have : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  linear_combination cost + (1 - t) * exp s * hq + p * exp s * tv

lemma inter_raise (g : R.Good P B) (hx : Chamber.Fits P B x)
    (hlr : l ≤ r) (hs : x.support ≤ Band.Ico l r) (hp : 0 ≤ p)
    (hu : u ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) (hh : t + p * exp r ≤ h) :
    area o (R.rect (x.scale u) h ⊓ shift (R.bend x p 0) t) =
      (u - u^2/2) * (p * x.cost) + u * (t * x.mass) := by
  have hth := (le_add_of_nonneg_right (mul_nonneg hp (exp_pos r).le)).trans hh
  rw [inf_comm]
  change area o (_ ⊓ R.prism.strip 0 h (R.stroke x u)) = _
  rw [raised R.prism (g.bend_floor hp le_rfl hx) ht hth, (g.ramp hx).rk_eq hu]
  have lo : rate p 0 r ≤ h-t := by unfold rate; linarith only [hh]
  change area o (_ ⊓ R.rect (x.scale u) (h-t)) + _ = _
  rw [g.inter_bend hp le_rfl hx hs hlr hu lo]
  ring

end

/-- If we read by either child below `z` (the raised bend), these readings
are both inside the parent reading below `z`. If already the excess of
their area sum over the latter matches our overlap bound, it's a spanning,
and the overlap is sharp and sits below `z`. -/
lemma spanning {X : Type} [Lattice X] [Ranked X] {o x y z p : X} {κ : ℝ}
    (hx : x ≤ p) (hy : y ≤ p) (ho : area o (x ⊓ y) ≤ κ)
    (hex : area o (x ⊓ z) + area o (y ⊓ z) - area o (p ⊓ z) = κ) :
    p ⊓ z = (x ⊓ z) ⊔ (y ⊓ z) ∧ x ⊓ y ≤ z ∧ area o (x ⊓ y) = κ := by
  have h₁ := sup_le (inf_le_inf hx (le_refl z)) (inf_le_inf hy le_rfl)
  have h₂ : x ⊓ z ⊓ (y ⊓ z) ≤ x ⊓ y := inf_le_inf inf_le_left inf_le_left
  have hm := rk_sup_add_rk_inf (x ⊓ z) (y ⊓ z)
  unfold area at *
  refine ⟨(eq_of_le_of_rk_ge h₁ ?_).symm, ?_, ?_⟩
  · linarith only [ho, hex, hm, rk_mono h₂]
  · have hz := eq_of_le_of_rk_ge h₂ (by linarith only [ho, hex, hm, rk_mono h₁])
    rw [← hz]
    exact inf_le_left.trans inf_le_right
  · linarith only [ho, hex, hm, rk_mono h₁, rk_mono h₂]

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Split
