module

public import OAI.NumberTheory.ShaFiniteness.Flags.Action
public import OAI.NumberTheory.ShaFiniteness.Tape.Read
public import OAI.NumberTheory.ShaFiniteness.Ops.States
public import OAI.NumberTheory.ShaFiniteness.Flags.Asymptotic

/-!
# Vertical readout of state flags

On the auxiliary digit `V d`, flags pushed by `FS.readout`. This readout will be used in
the crossing comparison; in particular we have **exact** distance-squared proportionality
on flags in a cheap sublattice, and asymptotic distance-squared proportionality on all states.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.FS
open OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} [TapeTheory] (S : FS D) (q : Nat.Primes) {d : ℝ}

/-- Vertical digit readout of a state cut. -/
def readout (d) (X : S.states) := S.tape.read q d X

theorem neutral_readout (d X) : (S.V d).Neutral (S.readout q d X) :=
  S.tape.neutral_read q d (S.adm X)

theorem grade_readout (hd : 0 ≤ d) : Grade d (S.readout q d) where
  nonneg := hd
  top := S.tape.read_top ..
  mono := fun X Y => S.tape.read_mono q d (S.adm X) (S.adm Y)
  len_eq X := S.tape.len_read q hd (S.adm X)

theorem readout_motion (d g X) :
    S.readout q d (S.motion g X) = S.sendMotion d g (S.readout q d X) :=
  S.tape.read_motion q d g (S.adm X)

theorem readout_inf (d) {X Y} (h : S.Cheap X) (k : S.Cheap Y) :
    S.readout q d (X ⊓ Y) = S.readout q d X ⊓ S.readout q d Y :=
  S.tape.read_inf q d h k

theorem embed_readout_cheap (hd : 0 ≤ d) (L : CompleteSublattice S.states)
    (h : ∀ X : L, S.Cheap X) :
    Embed d (fun X : L => S.readout q d X) where
  nonneg := hd
  top := S.tape.read_top ..
  mono := fun _ _ h => (S.grade_readout q hd).mono h
  len_eq _ := (S.grade_readout q hd).len_eq _
  inf X Y := S.readout_inf q d (h X) (h Y)

theorem gap_readout_tendsto (hd : 0 ≤ d) (X Y : S.states) :
    Tendsto (fun q => gap (S.readout q d X) (S.readout q d Y))
      cofinite (𝓝 (d * gap X Y)) :=
  S.tape.tendsto_gap_read hd (S.adm X) (S.adm Y)

variable [FlagTheory.{1}]

theorem dist_push_readout_tendsto (hd : 0 ≤ d) (x y : S.State) :
    Tendsto (fun q => dist (pushF (S.readout q d) x) (pushF (S.readout q d) y) ^ 2)
      cofinite (𝓝 (d * dist x y ^ 2)) := by
  have : IsCountablyGenerated (cofinite : Filter Nat.Primes) := by
    rw [← (show Function.Injective (fun q : Nat.Primes => q.val) from Subtype.val_injective).comap_cofinite_eq,
      Nat.cofinite_eq_atTop]
    infer_instance
  exact Push.dist_push_sq_tendsto (fun q => (S.grade_readout q hd).toPush) (S.gap_readout_tendsto hd) x y

theorem cut_push_readout (hd : 0 ≤ d) (x : S.State) (t) :
    cut (pushF (S.readout q d) x) t = S.readout q d (cut x t) :=
  (S.grade_readout q hd).toPush.cut_push x t

theorem push_readout_motion (hd : 0 ≤ d) (g) (x : S.State) :
    pushF (S.readout q d) (gateAct S.motion g x) =
      gateAct (S.sendMotion d) g (pushF (S.readout q d) x) := by
  refine cut_ext fun t => ?_
  rw [cut_gateAct,S.cut_push_readout q hd,S.cut_push_readout q hd,cut_gateAct,S.readout_motion]

open MeasureTheory

theorem dist_push_readout_cheap (hd : 0 ≤ d) {x y : S.State}
    (hx : ∀ t, S.Cheap (cut x t)) (hy : ∀ t, S.Cheap (cut y t)) :
    dist (pushF (S.readout q d) x) (pushF (S.readout q d) y) ^ 2 = d * dist x y ^ 2 := by
  refine dist_sq_of_displ hd (displ_scale_of_call hd (fun r => ?_))
  rw [call,call,← integral_gap_cut,← integral_gap_cut y,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [cut_shift,S.cut_push_readout q hd]
  exact S.tape.gap_read q hd (hy _) (hx _)

theorem push_readout_cadd (hd : 0 ≤ d) {x y : S.State}
    (hx : ∀ t, S.Cheap (cut x t)) (hy : ∀ t, S.Cheap (cut y t)) :
    pushF (S.readout q d) (cadd x y) =
      cadd (pushF (S.readout q d) x) (pushF (S.readout q d) y) :=
  (S.grade_readout q hd).toPush.push_cadd (S.dist_push_readout_cheap q hd hx hy)

end OAI.NumberTheory.ShaFiniteness.FS
