module

public import OAI.NumberTheory.ShaAV.SF.Activation.Operator
public import OAI.NumberTheory.ShaAV.SF.Activation.Day
import OAI.NumberTheory.ShaFiniteness.Cross.Reference
import OAI.NumberTheory.ShaFiniteness.Activation.Perturb
import OAI.NumberTheory.ShaFiniteness.Activation.Parallax
import OAI.NumberTheory.ShaAV.SF.Activation.Bandwidth

/- Modified from ShaFiniteness.Activation.Recenter; see also credits in ShaFiniteness. -/

/-!
# Motion of probe offsets under re-centering

On the charged bar, a re-centering fixes every probe-fresh
input, and moves offsets little via the approximate band bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]
variable (m : FinEmb d.K d.arena.p)

local notation "iris" => Board.Eye.iris (c.day m)
local notation "see" => Board.Eye.see (c.day m)
local notation "R" => c.offset w N

/-- Convenient scale for small distances on the charged bar. -/
@[money_unfold] def mist : ℝ := √(scale c.q * u.P) / u.L ^ (0.03:ℝ)

lemma day_rate :
    rate (F (c.day m).bar.Cut) = u.P * (actSlot c.q).width := by
  rw [rate_F, (c.day m).grade.total_eq]
  exact congrArg (u.P * ·) c.vol

lemma iris_cap {a b} {x : c.Flag} (hx : InCap a b x) : InCap a b (iris x) :=
  Cross.Run.push_cap (c.day m).grade.toPush hx

structure Translation (V : d.script.Bop) : Prop where
  ok (σ) : TranslateV w (d.script.emb m σ) (V σ)

namespace Translation

variable {c w m} {V : d.script.Bop} (h : c.Translation w m V)
include h

lemma pure : V.Pure := fun σ => (h.ok σ).pure

lemma turn : (c.day m).Turn V :=
  (c.day m).turn (fun σ => (h.ok σ).rat) (h.pure.safe _)
    (fun σ => Op.Supported.mono (h.ok σ).inv_pure
      (Set.singleton_subset_iff.mpr c.l.safe.one_mem))
    (fun σ => (h.ok σ).unit) (fun σ => (h.ok σ).here)

lemma fixes {x : c.Flag} (hx : ∀ t, c.P.Fresh w.probe (cut x t)) :
    warp (see V) (iris x) = iris x := by
  refine warp_eq fun t => ?_
  rw [(c.day m).cut_iris]
  exact (c.day m).map_trace_le h.turn.valid
    (hx t h.turn.valid.rat h.pure (fun σ => (h.ok σ).onPort))

variable {N}

lemma motion_offset (fine : u.P ^ (100*A) ≤ N) :
    dist (warp (see V) (iris R)) (iris R) ≤ c.mist := by
  have cap := c.iris_cap m (c.cap_offset w N)
  have leak (t) : gap (cut (warp (see V) (iris R)) t) (cut (iris R) (t - 1 / u.L)) ≤ 0 := by
    rw [cut_warp h.turn.bijective]
    apply le_of_eq
    apply gap_of_le
    refine (c.day m).map_iris_flag h.turn.valid (fun σ => ?_) t
    obtain ⟨Q,_,_,d,k⟩ := (h.ok σ).narrow
    exact ⟨Q,d, fun x y g e => w.band_tilt fine (k x y g e)⟩
  refine le_of_sq_le_sq ?_ (by money)
  refine (Arch.dist_sq_of_leakage (by money) (cap.warp _) cap
    (by simp) (by money) leak).trans ?_
  rw [c.day_rate, actSlot_width, mul_zero, zero_add]
  money

lemma motion (fine : u.P ^ (100*A) ≤ N)
    {x : c.Flag} (hx : ∀ t, c.P.Fresh w.probe (cut x t)) :
    dist (warp (see V) (iris (cadd x R))) (iris (cadd x R)) ≤ c.mist := by
  have he : iris (cadd x R) = cadd (iris x) (iris R) :=
    (c.day m).iris_block (c.fits_racks w N hx) _
  rw [he, warp_cadd, h.fixes hx]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self, zero_add]
  exact h.motion_offset fine

end Translation

lemma iris_cancel {x y : c.Flag}
    (hx : ∀ t, c.P.Fresh w.probe (cut x t))
    (hy : ∀ t, c.P.Fresh w.probe (cut y t)) :
    dist (iris (cadd x R)) (iris (cadd y R)) = dist (iris x) (iris y) :=
  (c.day m).dist_iris_block (c.fits_racks w N hx) (c.fits_racks w N hy) _

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
