module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Organ
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MeshMore
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.CAT0Basic

/-! Striking a high note. Estimates before projection. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Organ.Stop
open Pitch

variable {g : Geo} {o : Organ g} (a : o.Stop)

abbrev next := a.A.prod o.B
def port := a.p.trans (.left _ o.B)
def back := g.S.screen.adjoin a.v o.d

def step (z : g.F.board.Flag a.next) : o.Stop := ⟨_, a.port, z, a.back⟩

variable (s : Scale)

def pulse : Pulse g a.A o.B where
  fresh := o.d
  gate i := (o.tapAt a.p i).symm
  fraction := 1/2
  v₁ := o.T.tag a.port (s.M^1000)
  v₂ := o.T.tag a.port (-(s.M^1000))
  v₃ := 0

abbrev stage (H : Box) := g.stage a.y (g.box .high H)
abbrev input (H : Box) := (a.pulse s).input a.y H

def mid (H : Box) :=
  let X := a.stage H
  interp (X.base o.d) (X.act (fun i => (o.tapAt a.p i).symm) (X.base o.d)) (1/2)

lemma finish (X : Screen g.S) (z z' : X.Flag a.next) :
    (a.pulse s).finish X z z' = chime o.T X a.port (s.M^1000) (interp z z' (1/2)) := by
  simp [pulse, Pulse.finish, chime]

lemma input_eq (H) :
    a.input s H = chime o.T (a.stage H).toScreen a.port (s.M^1000) (a.mid H) :=
  a.finish ..

lemma restored {s : Scale} {S} (j : o.Sound s S) (hv : Backdrop a.p a.v) (i) :
    g.S.run (o.tapAt a.p i).port a.back = a.back :=
  tap_back (o.col i) hv o.d j.fresh

lemma act_fixed {A : Alphabet} {ι : Type} [Fintype ι] {X : Scene g.S ι} (h : X.Sound)
    (k : ι → A.Gate A) (v : g.S.Flag A) (hv : ∀ i, g.S.run (k i).port v = v) :
    X.act k (X.play v) = X.play v := by
  rw [← h.draw_const, h.act_draw]
  simp only [hv]

lemma base_compare (gs : g.F.SlotLaw) (side : Side) (b : Box) {A B}
    (y : g.F.board.Flag A) (v : g.S.Flag A) (d : g.S.Flag B) :
    let X := g.stage y (g.box side b)
    dist (X.base d) (X.play (g.S.screen.adjoin v d)) ≤ dist y (g.F.board.play v) := by
  intro X
  unfold Stage.base
  rw [Screen.play_adjoin, Screen.dist_adjoin_left]
  have z := gs.upright_reduce (x := g.box side b) (box_mass_pos ..)
  simpa only [Beam.flag_play] using! z.dist_le y (g.F.board.play v)

variable {s} {S : Set Nat.Primes} (j : o.Sound s S)

include j

lemma mid_energy (gs : g.F.SlotLaw) (hv : Backdrop a.p a.v) (H) :
    dist (a.mid H) ((a.stage H).play a.back)^2 ≤ a.energy - a.hi H ^ 2 / 4 := by
  let X := a.stage H
  let k := o.tapAt a.p
  let u := X.base o.d
  let w := X.act (fun i => (k i).symm) u
  have h : X.Sound := g.scene_sound gs _
  have hw : X.act k w = u := h.act_act_symm ..
  have d : dist u w = a.hi H := by
    rw [← h.dist_act k, hw, dist_comm]
    rfl
  have eq : dist w (X.play a.back) = dist u (X.play a.back) := by
    rw [← h.dist_act k, hw, act_fixed h k a.back (a.restored j hv)]
  refine (dist_interp_sq_le u w (X.play a.back) mh0 mh1).trans ?_
  rw [eq, d]
  have e : dist u (X.play a.back) ^ 2 ≤ a.energy :=
    pow_le_pow_left₀ dist_nonneg (base_compare gs _ _ _ _ _) 2
  linarith

lemma input_energy (gs : g.F.SlotLaw) (hv : Backdrop a.p a.v) (H) :
    dist (a.input s H) ((a.stage H).play a.back)^2 ≤ a.energy - a.hi H ^ 2 / 4 := by
  apply le_trans _ (a.mid_energy j gs hv H)
  apply pow_le_pow_left₀ dist_nonneg
  rw [a.input_eq s]
  have h : Backdrop a.port a.back := hv.adjoin _
  have d := chime_dist o.T (a.stage H).toScreen a.port (s.M^1000) (by positivity)
    (a.mid H) ((a.stage H).play a.back)
  rwa [chime_fix _ _ _ _ h] at d

omit j in
lemma input_toll (s : Scale) (H) :
    2*s.M^1000 * toll o.T (a.stage H).toScreen a.port (a.input s H) ≤
      dist (a.mid H) 0 ^ 2 := by
  rw [a.input_eq]
  exact toll_chime _ _ _ _ (by positivity) _

lemma input_calm (gs : g.F.SlotLaw) {e : ℝ} (he : 0 ≤ e)
    (hc : Calm g.F.board.toRack o.q a.y e) (H) :
    Calm (a.stage H).toRack o.q (a.input s H) (e + 3*(1/s.M^1005)) := by
  have mp : 0 ≤ s.M := Nat.cast_nonneg _
  rw [a.input_eq, chime]
  let X := (a.stage H).toScreen
  have cm : Calm X.toRack o.q (a.mid H) (e + 1/s.M^1005) :=
    hc.pulse_pair gs _ j.calm_d _ (by positivity)
  have tag (t) (h : |t| ≤ s.M^1000) :
      Calm X.toRack o.q (X.play (o.T.tag a.port t)) (1/s.M^1005) :=
    ((j.calm_Y t h).run a.port).play X
  have m := pow_nonneg mp 1000
  exact ((cm.add (tag _ (abs_of_nonneg m).le)).add
    (tag _ ((abs_neg _).trans (abs_of_nonneg m)).le)).mono (by linarith)

lemma crossing {e : ℝ} (he : 0 ≤ e) (hc : Calm g.F.board.toRack o.q a.y e)
    (ha : o.T.mass a.A ≤ s.M^220)
    {L H} (hl : s.Low L) (hh : s.High H)
    (w : Crossing g) (hw : Crossing.OK S L H w) :
    w.motion (w.after (a.pulse s) a.y) o.d (o.pluckAt a.port) ≤
      w.motion (w.beam.flag a.y) o.d (o.pluckAt a.p) + (e + 2*(1/s.M^1005)) := by
  have mp : 0 ≤ s.M := Nat.cast_nonneg _
  let x := w.beam.flag a.y
  let r := o.row w.low
  let X := w.screen
  change bend X a.port r o.d ((a.pulse s).finish ..) ≤ bend X a.p r o.d x + _
  rw [a.finish]
  refine (bend_chime _ _ _ _ _ _ (j.restore _) (pow_nonneg mp _) _).trans ?_
  apply bend_mid
  · change bend X a.port r o.d (X.adjoin x o.d) ≤ _
    rw [port, bend_adjoin]
    exact le_add_of_nonneg_right (add_nonneg he (mul_nonneg (by norm_num)
      (one_div_nonneg.mpr (pow_nonneg mp _))))
  · obtain ⟨f, fix, err⟩ := j.fits hl hh w hw a.p ha
    have cx : Calm X.toRack o.q x e := hc.beam ⟨hw.rk_cut⟩
    exact bend_tap X x a.p r o.d f (o.col w.high) o.d fix
      (((cx.adjoin j.calm_d).adjoin j.calm_d).mono (by linarith only)) err

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Organ.Stop
