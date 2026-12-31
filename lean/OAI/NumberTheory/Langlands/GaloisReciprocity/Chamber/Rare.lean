module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Project
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Upright
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps

/-!
# Rare-label motions

Uniform control of how an active flag moves under any sufficiently rare
permutation, **on any larger alphabet of bounded log size** to which it
has been carried via a port. The uniformity (even across panes in a single
Pulse) means we can pass through projection with negligible additive loss.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch

variable {A B : Alphabet} {S : Static} {r t : ℝ}

abbrev Rare := (B : Alphabet) → B.Gate B → Prop

def Calm (R : Rack) (q : Rare) (x : R.Flag A) (e : ℝ) :=
  ∀ ⦃B : Alphabet⦄ (p : Port A B) (k : B.Gate B), q B k → portMotion R x p k ≤ e

variable {q : Rare}

lemma mh0 : (0:ℝ) ≤ 1/2 := by norm_num
lemma mh1 : (1:ℝ)/2 ≤ 1 := by norm_num

namespace Calm

variable {R : Rack} {x y : R.Flag A}

lemma mono (h : Calm R q x r) (le : r ≤ t) : Calm R q x t :=
  fun _ p k a => (h p k a).trans le

lemma run (h : Calm R q x r) (f : Port A B) : Calm R q (R.run f x) r := by
  intro C p k a
  simpa [portMotion, Rack.run_trans] using h (f.trans p) k a

lemma zero (R : Rack) : Calm R q (0 : R.Flag A) 0 := by
  intro B p k a
  simp [portMotion]

lemma add (h : Calm R q x r) (l : Calm R q y t) : Calm R q (x+y) (r+t) := by
  intro B p k a
  rw [portMotion, Rack.run_add, Rack.run_add, ← Score2.coneAdd_eq, ← Score2.coneAdd_eq]
  exact (dist_coneAdd_le ..).trans (add_le_add (h p k a) (l p k a))

lemma mid (h : Calm R q x r) (l : Calm R q y r) : Calm R q (interp x y (1/2)) r := by
  intro B p k a
  unfold portMotion
  have run_mid {A B : Alphabet} (p : Port A B) (x y : R.Flag A) :
      R.run p (interp x y (1/2)) = interp (R.run p x) (R.run p y) (1/2) := by
    simp only [Score2.interp_eq _ _ mh0 mh1, Rack.run_add, Rack.run_scale]
  rw [run_mid, run_mid]
  refine (dist_interp_interp_le _ _ _ _ mh0 mh1).trans ?_
  have hx := h p k a
  have hy := l p k a
  unfold portMotion at hx hy
  linarith

lemma move (h : Calm R q x r) (hy : dist y x ≤ t) : Calm R q y (r + 2*t) := by
  intro B p k a
  refine (dist_triangle4 _ (R.run p x) (R.run k.port (R.run p x)) _).trans ?_
  rw [R.dist_run, R.dist_run k.port, R.dist_run, dist_comm x]
  have hx := h p k a
  unfold portMotion at hx
  linarith

lemma play {d : S.Flag A} (h : Calm S.toRack q d r) (X : Screen S) :
    Calm X.toRack q (X.play d) r := by
  intro B p k a
  unfold portMotion
  rw [← Screen.play_run, ← Screen.play_run, Screen.dist_play]
  rcases X.rank_spec with e | e
  · simp [e]
    exact dist_nonneg.trans (h p k a)
  · simpa [e, portMotion] using h p k a

lemma adjoin {X : Screen S} {x : X.Flag A} (h : Calm X.toRack q x r)
    {d : S.Flag B} (l : Calm S.toRack q d t) :
    Calm X.toRack q (X.adjoin x d) (r + t) :=
  add (h.run _) ((l.play X).run _)

lemma beam {X Y : Screen S} {x : X.Flag A} (h : Calm X.toRack q x r)
    {b : Beam X Y} (hb : b.Upright) : Calm Y.toRack q (b.flag x) r := by
  intro B p k a
  rw [portMotion, ← Beam.flag_run, ← Beam.flag_run]
  exact (hb.dist_le ..).trans (h p k a)

lemma scene {ι : Type} [Fintype ι] {X : Scene S ι} (s : X.Sound) {x : X.Flag A}
    (hr : 0 ≤ r)
    (h : ∀ i, (X.pane i).rank = 1 →
      Calm (X.pane i).toRack q ((X.res i).flag x) r) :
    Calm X.toRack q x r := by
  intro B p k a
  refine Scene.Sound.dist_le s _ _ hr ?_
  intro i hi
  rw [Beam.flag_run, Beam.flag_run, Beam.flag_run]
  exact h i hi p k a

lemma pulse_pair {g : Geo} {y : g.F.board.Flag A} (h : Calm g.F.board.toRack q y r)
    (s : g.F.SlotLaw) (X : Shape g.K)
    {d : g.S.Flag B} (l : Calm g.S.toRack q d t)
    (k : g.Addr → (A.prod B).Gate (A.prod B)) (hr : 0 ≤ r + t) :
    let T := g.stage y X
    Calm T.toRack q (interp (T.base d) (T.act k (T.base d)) (1/2)) (r + t) := by
  intro T
  have a : T.Sound := g.scene_sound s X
  have m (i : g.Addr) (hi : (T.pane i).rank = 1) :
      Calm (T.pane i).toRack q ((T.res i).flag (T.base d)) (r + t) := by
    unfold Stage.base
    rw [Beam.flag_adjoin]
    refine adjoin ?_ l
    let Y := g.C.cell X i
    change Calm (g.F.slot Y).toRack q
      ((g.F.res ((g.C.partition X).mask i)).flag ((g.F.reduce X).flag y)) r
    rw [← Beam.flag_comp, Surface.res, s.crop_reduce]
    exact h.beam (s.upright_reduce ((s.slot_rank Y).mp hi))
  refine (scene a hr m).mid (scene a hr ?_)
  intro i hi
  rw [Scene.Sound.res_act a]
  exact (m i hi).run _

end Calm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
