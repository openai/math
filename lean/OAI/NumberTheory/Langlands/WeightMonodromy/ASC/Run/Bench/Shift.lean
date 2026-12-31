module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Estimates
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench.Heat
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Optics
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Station
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Return from sensor to passive measurements
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench

open GaloisReciprocity

/-- If two measurements are within ε on every pane after a local change of
variables preserving score U, their pairings against U differ by
O(ε times the *global* norm of U). -/
theorem shift_split {S : Static} {X : Screen S} {B : Alphabet}
    {ι : Type} [Fintype ι] {Y : ι → Screen S}
    {b : ∀ i, Beam X (Y i)} {w : ι → ℝ} (s : Split X Y b w)
    (p : ι → Port B B) (U V W : X.Flag B) {ε : ℝ} (he : 0 ≤ ε)
    (hu : ∀ i, (Y i).run (p i) ((b i).flag U) = (b i).flag U)
    (hv : ∀ i, dist ((b i).flag V) ((Y i).run (p i) ((b i).flag W)) ≤ ε) :
    U.pair V ≤ U.pair W + dist U 0 * ε := by
  let Z := s.paste fun i => (Y i).run (p i) ((b i).flag W)
  have hz i : (b i).flag Z = (Y i).run (p i) ((b i).flag W) := s.flag_paste ..
  have d : dist V Z ≤ ε := split_dist s he fun i => by rw [hz]; exact hv i
  have e : U.pair Z = U.pair W := by
    rw [s.pair_eq, s.pair_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have eq := (Y i).pair_run (p i) ((b i).flag U) ((b i).flag W)
    rw [hu i] at eq
    rw [hz, eq]
  rw [← e]
  exact (pair_err U V Z).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left d dist_nonneg))

variable {K : Sky} {S : Static} {I : Type} [Fintype I]
  {F : Surface K S} {P : Palette S K.G I} {E : Engine F P}
  {k : Knobs} {q : I → Nat.Primes}
variable (j : Bench k E q)

variable [Fintype K.G] (i : I)

theorem focus_hook (g l : K.G) :
    dist ((j.focus i g l).flag (j.probe i))
      ((j.pane i g l).run (P.hook i g l).port ((j.focus i g l).flag (j.dry i))) ≤ k.tiny := by
  rcases (j.pane i g l).rank_spec with z | u
  · rw [(j.pane i g l).trivial_flag ((j.focus i g l).flag _) z,
      (j.pane i g l).trivial_flag ((j.pane i g l).run _ _) z, dist_self]
    exact k.tiny_pos.le
  rw [focus_probe, focus_dry, Rack.run_add, run_beamed_ramp j.h.slot, ← Screen.play_run]
  apply (dist_add ..).trans
  rw [dist_self, add_zero]
  apply (play_dist ..).trans
  rw [run_trim, run_trim]
  apply (trim_dist ..).trans
  exact j.h.trial.hit i g l (meets ((j.h.lens.lens_rank (j.pane_on i g l)).mp u))

theorem raw_hook :
    let U := (j.left i).flag j.raw
    U.pair (j.probe i) ≤ U.pair (j.dry i) + k.norm * k.tiny := by
  intro U
  have hu : dist U 0 ≤ k.norm :=
    (beam_size _ (j.left_rk i) _).trans j.raw_size
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu k.tiny_pos.le))
  apply shift_split (j.panes i) (fun p => (P.hook i p.1 p.2).port) _ _ _ k.tiny_pos.le
  · intro p
    dsimp only [U]
    rw [focus_left, ← Beam.flag_run, panel_hook]
  · exact fun p => j.focus_hook i p.1 p.2

public theorem shift :
    let V := (j.left i).flag j.result
    V.pair (j.probe i) - V.pair (j.dry i) ≤ k.slack := by
  intro V
  let U := (j.left i).flag j.raw
  have d : dist U V ≤ k.leak := (beam_dist _ (j.left_rk i) _ _).trans j.leak
  have use_err (R T W : (j.meter i).Flag P.full) (hd : dist R T ≤ k.leak)
      (hw : W.InRange (-(2*k.r)) (2*k.r)) :
      R.pair W ≤ T.pair W + k.leak * (2*k.r) :=
    (pair_err_left R T W).trans (add_le_add le_rfl
      (mul_le_mul hd (size_le _ hw (by positivity [j.h.r]) ((j.meter i).rk_le_one _))
        dist_nonneg (dist_nonneg.trans hd)))
  unfold Knobs.slack
  linarith only [use_err U V _ d (j.dry_range i), j.raw_hook i,
    use_err V U _ ((dist_comm ..).trans_le d) (j.probe_range i)]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench
