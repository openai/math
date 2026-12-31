module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow.Regime.Mesh
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow.Regime.Fold
public import OAI.NumberTheory.Langlands.LatticeModifications.Length
import OAI.NumberTheory.Langlands.Fr.Clear
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Calibration and activation on short trajectories
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow
open Real Filter Compression EN ArithmeticIntersections.Meters
set_option autoImplicit false

namespace Regime

variable {ι : Type} [Fintype ι] (q : Regime ι)

/-- Strong thresholds on top of the purely numerical regime. -/
structure Ready : Prop where
  fired : Fired q.m
  zoom : Fired (Ink.zoom q.s)
  ripe : RipeAt (Ink.zoom q.s) (body q.s) q.coarse
  slimRipe : RipeAt q.m (body q.s) q.slim
  acc : Accuracy twiceK q.L q.eps
  real : realC ≤ q.m.lg

variable [DecidableEq ι] {p : Nat.Primes} {H : Geo finiteKit}

structure Scene (P : PhysicalModel p H) (w : ℝ) (T : Traj p ι) : Prop extends q.Ready where
  player : Player P w
  sane : T.Sane
  bound : T.Bounded (body q.s)

abbrev run (P : PhysicalModel p H) {M : Lab finiteKit} (z : Msg ι Unit M) (T : Traj p ι) :=
  played P z T.Λ T.M

abbrev net (H : Geo finiteKit) (w : ℝ) :=
  q.coarse.net H w

variable {q} {P : PhysicalModel p H} {w : ℝ} {T : Traj p ι}

namespace Scene
open Traj
variable {d : ℝ} (h : q.Scene P w T)
include h

lemma wp : 0 < w := h.player.good.pos

lemma any_env (d : ℝ) : ∃ E : Env p ι, E.Bounds T d := by
  obtain ⟨_,b⟩ := (Fr.eventually_bounds 1 h.sane.step d).exists
  exact ⟨⟨_,_,_⟩,rfl,b⟩

lemma slimLaw : ShellLaws q.m (body q.s) P w q.slim :=
  h.fired.shell h.player h.slimRipe

lemma coarseLaw : ShellLaws (Ink.zoom q.s) (body q.s) P w q.coarse :=
  h.zoom.shell h.player h.ripe

variable {E : Env p ι}

lemma ok (hd : 0 ≤ d) (he : E.Bounds T d) {M} {z : Msg ι Unit M} (hz : z.Valid) :
    OK w z E.dest d (E.point P T.M d) :=
  h.slimLaw.ok _ hz hd he.bounds

lemma expr (hd : 0 ≤ d) (he : E.Bounds T d) {M} {z : Msg ι Unit M} (hz : z.Valid) :
    run P z T d = compress z E.dest d (E.point P T.M d) := by
  rw [run, ← he.eq]
  exact h.slimLaw.played_eq E hz hd he.bounds

lemma cheap (hd : 0 ≤ d) (he : E.Bounds T d) :
    cost q.slim E.dest d (E.point P T.M d) ≤ q.m.soot * d * w :=
  h.slimLaw.played_cost h.bound hd he

lemma active (hd : 0 ≤ d) (he : E.Bounds T d) :
    Twice.Active w q.eps q.slim q.coarse E.dest d (E.point P T.M d) where
  fine := h.ok hd he h.slimRipe.valid
  coarse := h.ok hd he q.coarse_valid
  fine_cost := by
    growth unfold [Micro.soot,eps,pot]
      [h.cheap hd he,q.nBits,q.nBitsLow,q.big,q.brash,q.tiny,h.wp,hd]
  coarse_cost := by
    apply (h.coarseLaw.played_cost h.bound hd he).trans
    growth unfold [Micro.soot,eps,pot] [q.big,Ink.zoom_lg q.big.1,h.wp,hd]

variable [ShellBaseAPI]

lemma cal (hd : 0 ≤ d) (he : E.Bounds T d) :
    calLen w q.coarse E.dest d (E.point P T.M d) = w * d * q.net H w := by
  rw [h.coarseLaw.calLen_point q.coarse_valid hd he,h.sane.mean,net]
  ring

lemma short (hd : 0 < d) (he : E.Bounds T d) :
    Twice.Shortens w q.eps q.slim q.coarse E.dest d (E.point P T.M d) := by
  obtain ⟨D,hD,test⟩ := h.bound
  let t := min 1 (D/d)
  have ht : 0 < t := lt_min one_pos (div_pos hD hd)
  have ht' : t ≤ 1 := min_le_left ..
  obtain ⟨S,hs,hs'⟩ := (test.mono (D' := t*d)
    ((le_div_iff₀ hd).mp (min_le_right ..)) le_rfl).bounds
  have hp := (mul_pos ht hd).le
  refine ⟨t,ht,ht',_,_,_,h.active hp hs,?_,?_,?_⟩
  · rw [h.cal hp hs,h.cal hd.le he]
    ring
  · rw [← h.expr hp hs h.slimRipe.valid, ← h.expr hd.le he h.slimRipe.valid]
    refine (h.slimLaw.radial h.bound hd.le ⟨ht.le,ht'⟩).trans ?_
    growth unfold [eps,pot,Micro.soot] [q.brash,q.big,q.tiny,h.wp,ht,hd]
  · obtain ⟨L,hl,hx⟩ := (h.zoom.patch h.ripe hs.ok hs').mark.wide
    refine ⟨L,hl,fun x => (hx x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    unfold Micro.smoke
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

end Scene

variable (q)

abbrev Noise (cell : Cell) := (Twice.box ι cell).noise.lab
abbrev auxLab := Noise (ι := ι) q.aux
abbrev snow (H : Geo finiteKit) := (Twice.box ι q.aux).thermal H
abbrev stack (P : PhysicalModel p H) (T : Traj p ι) (d : ℝ) :=
  run P q.slim T d ⊗ₑ q.snow H d

variable {R : Cell} {J : Lab finiteKit}
abbrev second (R : Cell) (J : Lab finiteKit) :=
  Twice.Gate ι q.N q.C q.aux R J

def Greet (e : q.second R J) := Twice.Works q.L q.eps q.slim q.coarse e

variable {q}

omit [DecidableEq ι] in
lemma Ready.second_gate [TwiceAPI] (h : q.Ready) :
    ∃ R J, ∃ e : q.second R J, q.Greet e := by
  obtain ⟨R,J,n,setup⟩ := q.setup
  exact ⟨R,J,TwiceAPI.twice h.acc setup⟩

lemma Scene.two [ShellBaseAPI] (h : q.Scene P w T) {e : q.second R J}
    (hg : q.Greet e) {d : ℝ} (hd : 0 ≤ d) :
    let x := push e (q.stack P T d)
    |entropy (.fst ..) x + w * d * q.net H w| ≤ q.L⁻¹ * d * w ∧
    dist (heat (.fst ..) x d) (warm (run P q.coarse T d) d ⊗ₑ
      ((Twice.box ι R).thermal H d ⊗ₑ 0)) ≤ q.L⁻¹ * d * √w := by
  obtain ⟨E,he⟩ := h.any_env d
  rw [stack,h.expr hd he h.slimRipe.valid,h.expr hd he q.coarse_valid,
    ← h.cal hd he]
  have H := hg (h.active hd he) (fun hd => h.short hd he)
  exact ⟨H.1,H.2.1⟩

end Regime

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow
