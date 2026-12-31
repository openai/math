module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Mild
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
Pairing with a mild flag only sees the clipped part
of any tame flag, at any superpolynomial cutoff.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse _root_.MeasureTheory

section
variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {x : Score2 L}

lemma pair_clip_error {r s : ℝ} (hx : x.InRange (-s) s) (hs : 0 ≤ s)
    (y : Score2 L) (hr : 0 < r) :
    |x.pair (y.clip (-r) r) - x.pair y| ≤ s / r * y.pair y := by
  have f := x.realizes_fst y
  have g := x.realizes_snd y
  let c := fun t : ℝ => max (min t r) (-r)
  have cm : Monotone c := fun _ _ h => max_le_max (min_le_min h le_rfl) le_rfl
  have g' := g.map c cm
  rw [← Score.clip_eq_map] at g'
  rw [Score2.toScore_clip, f.pair g', f.pair g, g.pair g, ← integral_sub, ← integral_const_mul]
  · refine (abs_integral_le_integral_abs ..).trans ?_
    apply integral_mono_of_nonneg (.of_forall (fun _ => abs_nonneg _))
      ((g.integrable_mul g y.l2 y.l2).const_mul _)
    filter_upwards [(f.inRange_iff _ _).mp hx] with p hp
    change |p.1 * c p.2 - p.1 * p.2| ≤ s / r * (p.2 * p.2)
    have b : |c p.2 - p.2| ≤ p.2 ^ 2 / r := by
      rw [le_div_iff₀ hr]
      dsimp only [c]
      rcases le_total p.2 r with h|h
      · rw [min_eq_left h]
        rcases le_total p.2 (-r) with h|h
        · rw [max_eq_right h,abs_of_nonneg (by linarith)]
          nlinarith
        · rw [max_eq_left h,sub_self,abs_zero,zero_mul]; positivity
      · rw [min_eq_right h,max_eq_left (by linarith),abs_of_nonpos (by linarith)]
        nlinarith
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul (abs_le.mpr hp) b (abs_nonneg _) hs).trans_eq (by ring)
  · exact f.integrable_mul g' x.l2 (Score2.l2 (y.clip ..))
  · exact f.integrable_mul g x.l2 y.l2

lemma norm_clip_le (y : Score2 L) {r : ℝ} (hr : 0 ≤ r) :
    dist (y.clip (-r) r) 0 ≤ dist y 0 := by
  have h : (0 : Score2 L).InRange 0 0 := ⟨le_rfl,le_rfl⟩
  have : (0 : Score2 L).clip (-r) r = 0 := Score2.toScore_injective (h.mono (neg_nonpos.mpr hr) hr).clip_eq
  simpa only [this] using Score2.dist_clip_clip_le y 0 (-r) r

end

variable [Scope] [Clock]
variable {r : ∀ [Tick], ℝ}

theorem Wide.root (h : Wide r) : Wide (Real.sqrt r) where
  pos := by pulse [h.pos] with p; positivity
  gap := by
    refine not_moderate.mp fun m => h.gap.not_moderate ?_
    have : glim r = glim (Real.sqrt r)^2 := by
      pulse [h.pos] with p; rw [Real.sq_sqrt p.le]
    rw [this]; exact m.pow _

variable {R : ∀ [Tick], Rack} {A : ∀ [Tick], Alphabet} {x y : ∀ [Tick], R.Flag A}

lemma gap_clip_le (x : ∀ [Tick], R.Flag A) (hr : 0 ≤ glim r) :
    gap (x.clip (-r) r) 0 ≤ gap x 0 := by
  apply ink_le; pulse [hr] with h; exact norm_clip_le _ h

lemma Tame.clip (hx : Tame x) (hr : 0 ≤ glim r) :
    Tame (x.clip (-r) r) :=
  hx.self.of_le (gap_nonneg ..) (gap_clip_le x hr)

lemma Mild.dot_clip (hx : Mild x) (hy : Tame y) (hr : Wide r) :
    dot x (y.clip (-r) r) = dot x y := by
  obtain ⟨z,hz,b⟩ := hx.approx hr.root
  rw [hz.gsubst_dot (hy.clip hr.pos.le), hz.gsubst_dot hy, dot_pair, dot_pair, ink_eq]
  have m : Moderate base (glim (y.pair y)) := by
    rw [← moderate_ink, ← dot_pair]
    exact hy.mdot hy
  refine (hr.root.invNegl.mul_moderate m).mono (leO_of_abs_le ?_)
  pulse [b,hr.pos] with hb hp
  rw [← Real.sqrt_div_self]
  exact (pair_clip_error hb (Real.sqrt_nonneg _) y hp).trans (le_abs_self _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
