module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Cellular
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Seed
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Optics.TailLight
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Tail
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Heavy
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Develop

/-!
# Continuation to Re s positive
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

variable (s : Corona L) {F G : Score L}


open Optics

private lemma iso (i) : IsDiscrete (s.M i).support := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro t ht
  let o := (Metric.closedBall t 1 ∩ (s.M i).support) \ {t}
  have k : o.Finite :=
    (s.discrete i _ (isCompact_closedBall ..)).subset sdiff_subset
  refine ⟨Metric.ball t 1 ∩ oᶜ, Metric.isOpen_ball.inter k.isClosed.isOpen_compl,
    Subset.antisymm ?_ ?_⟩
  · rintro x ⟨⟨h,h'⟩,hx⟩
    by_contra e
    exact h' ⟨⟨Metric.ball_subset_closedBall h,hx⟩,e⟩
  · exact singleton_subset_iff.mpr ⟨⟨Metric.mem_ball_self one_pos,
      fun h => h.2 rfl⟩,ht⟩

theorem continues {d : ℝ} (hd : 0 < d) (i : Mode L) (hi : i.offset = 0) :
    Continues d s.S (s.coeff i) (s.M i) := by
  obtain ⟨b,hb⟩ := s.develop i
  let y (z : ℂ) := z - 1/2
  let g := glint (s.M i)
  let f := fringe s.S b
  let k u := f u + g u / (2*π)
  refine ⟨fun z => d * k (y z), ?_, ?_⟩
  · intro z hz
    have p : 1/2 < (y z).re := by simp [y]; linarith
    have yp := (show (0:ℝ)<1/2 by norm_num).trans p
    have fL := (beta_limit s.finite hb.measurable hb.bound (z := y z)
      (by linarith)).2
    have gL := spectral_limit (s.tail i) yp
    have t := kernel_limit s.S (s.coeff i) (fun q => i.coeff_bound (s.joint q)) p
      (w := k (y z)) ((fL.add (gL.div_const _)).congr fun n => by
        rw [← hb.eq (streak_smooth ..) (streak_compact ..) ledge_pos (streak_low _ _)]
        unfold echoAt; rw [hi]; exact sub_add_cancel ..)
    convert t.neg.mul_left (d:ℂ) using 1
    · funext q
      simp only [y,stroke_series]
      split <;> ring
    · simp
  · intro z hz
    obtain ⟨H,ah,e⟩ := glint_single (s.tail i) (s.iso i) (y z)
    let r := Optics.residue (s.M i) (y z)
    change ∀ᶠ w in _, (w ≠ y z ∨ r = 0) → g w = r / (w-y z) + H w at e
    have af : AnalyticAt ℂ f (y z) := (beta_limit s.finite hb.measurable hb.bound
      (by simp [y]; linarith)).1
    have ay : AnalyticAt ℂ y z := analyticAt_id.sub analyticAt_const
    let J u := (d:ℂ) * (f u + H u / (2*π))
    have aj : AnalyticAt ℂ J (y z) :=
      analyticAt_const.mul (af.add ah.div_const)
    refine ⟨J ∘ y,aj.comp ay,?_⟩
    intro c
    have ec : (c:ℂ) = d * r / (2*π) := by
      simp [c,r,Optics.residue,y,sub_eq_zero]
      split <;> simp
    constructor
    · filter_upwards [nhdsWithin_le_nhds (ay.continuousAt.eventually e),self_mem_nhdsWithin]
        with v h (ne : v ≠ z)
      rw [ec]
      unfold k
      rw [h (.inl (by simpa [y] using ne)), show y v - y z = v-z by unfold y; ring]
      simp only [comp_apply,J]
      ring
    · intro hc
      have rz : r = 0 := by
        simpa [hc,hd.ne',Real.pi_ne_zero] using ec.symm
      have en := e.self_of_nhds (.inr rz)
      simp [rz] at en
      simp [J,k,en]

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
