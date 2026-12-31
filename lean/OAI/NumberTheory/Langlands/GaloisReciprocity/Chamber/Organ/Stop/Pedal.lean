module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Organ.Stop.Strike
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! Finite certificates for internal maximization. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Organ.Stop
open Pitch

variable {g : Geo} {o : Organ g}

structure Pedal (a : o.Stop) (s : Scale) (b : ℝ) (n : ℕ) : Prop where
  act : s.Activated g (((n:ℝ)+1)*b) a.y
  mass : o.T.mass a.A ≤ (n+1)*s.M
  backdrop : Backdrop a.p a.v
  hum : ∃ u ≤ n * s.M^201, Hum a.v u
  energy : a.energy + n * (1/s.M^4) ≤ s.M^202
  meter : a.meter ≤ 1/s.M
  calm : Calm g.F.board.toRack o.q a.y ((n+1)*(1/s.M^1000))
  lo {l} : s.Low l → a.lo l ≤ (n+1)*(1/s.M^500)

namespace Pedal
variable {a : o.Stop} {s : Scale} {b : ℝ} {n : ℕ}
variable (h : a.Pedal s b n) (m : 1024 ≤ s.M)
include h m

lemma count : (n:ℝ) ≤ s.M^206 := by
  have e : 0 ≤ a.energy := sq_nonneg _
  growth [m, h.energy, e]

lemma dist_le : dist a.y (g.F.board.play a.v) ≤ s.M^101 := by
  growth unfold [Stop.energy] [m, h.energy]

lemma size : o.T.mass a.A ≤ s.M^220 := by
  growth [h.count m, m, h.mass]

lemma muted (hi : ∀ H, s.High H → a.hi H ≤ 1/s.M) : a.Muted s :=
  ⟨h.backdrop, h.dist_le m, h.meter,
    fun l => by growth [m, h.count m, h.lo l],
    fun {H} => hi H⟩

variable {S : Set Nat.Primes} (j : o.Sound s S)

omit m in
lemma next_hum (j : o.Sound s S) :
    ∃ v ≤ ((n:ℝ)+1) * s.M^201, Hum a.back v := by
  obtain ⟨u, le, hu⟩ := h.hum
  obtain ⟨v, le', hv⟩ := j.hum
  exact ⟨_, by rw [add_mul, one_mul]; exact add_le_add le le', hu.lace hv⟩

include j

lemma soft_back : ∃ v ≤ s.M^420, Hum a.back v := by
  obtain ⟨v, le, hv⟩ := h.next_hum j
  exact ⟨_, by growth [m, h.count m, le], hv⟩

private lemma norm_le (X : Screen g.S) (x : X.Flag a.next) {k : ℝ}
    (le : dist x (X.play a.back)^2 ≤ a.energy - k^2/4) :
    dist x 0 ≤ s.M^220 := by
  have u : dist x (X.play a.back) ≤ s.M^101 := by growth [m, le, h.energy]
  have v : dist (X.play a.back) 0 ≤ s.M^210 := by
    obtain ⟨v, bnd, hv⟩ := h.soft_back m j
    rw [← X.play_zero, Screen.dist_play]
    growth [m, hv.dist_sq, bnd, X.rank_le_one, X.rank_nonneg]
  growth [m, u, v, dist_triangle x (X.play a.back) 0]

variable (gs : g.F.SlotLaw)
include gs

lemma norm_input (H) : dist (a.input s H) 0 ≤ s.M^220 :=
  h.norm_le m j _ _ (a.input_energy j gs h.backdrop H)

lemma meter_input (H) :
    toll o.T (a.stage H).toScreen a.port (a.input s H) ≤ 1/s.M^2 := by
  have r := h.norm_le m j _ _ (a.mid_energy j gs h.backdrop H)
  growth [m, r, a.input_toll s H, dist_nonneg (x := a.mid H) (y := 0)]

end Pedal

structure Echo (a : o.Stop) (s : Scale) (b : ℝ) (n : ℕ) (H : Box)
    (z : g.F.board.Flag a.next) : Prop where
  act : s.Activated g (((n:ℝ)+1)*b + b) z
  energy : (a.step z).energy ≤
    dist (a.input s H) ((a.stage H).play a.back)^2 + 1/s.M^5
  meter : (a.step z).meter ≤
    toll o.T (a.stage H).toScreen a.port (a.input s H) + 1/s.M^2
  port {C} (p : Port a.next C) (k : C.Gate C) :
    portMotion g.F.board.toRack z p k ≤
      portMotion (a.stage H).toRack (a.input s H) p k + 1/s.M^1001
  lo {l} : s.Low l → (a.step z).lo l ≤ a.lo l + 1/s.M^500

theorem Pedal.strike {a : o.Stop} {s b n} (h : a.Pedal s b n)
    (m : 1024 ≤ s.M) {S} (j : o.Sound s S) (gs : g.F.SlotLaw)
    {H} (hi : 1/s.M ≤ a.hi H) {z} (echo : a.Echo s b n H z) :
    (a.step z).Pedal s b (n+1) := by
  refine ⟨?_, ?_, h.backdrop.adjoin _, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast
    rw [add_mul, one_mul]
    exact echo.act
  · change o.T.mass (a.A.prod _) ≤ _
    push_cast
    rw [add_mul, one_mul, o.T.mass_prod]
    exact add_le_add h.mass j.small_B
  · push_cast
    exact h.next_hum j
  · push_cast
    rw [add_mul, one_mul]
    have gap : 1/s.M^4 + 1/s.M^5 ≤ a.hi H ^ 2 / 4 := by growth [m,hi]
    linarith only [h.energy, echo.energy, a.input_energy j gs h.backdrop H, gap]
  · growth [h.meter_input m j gs H, m, echo.meter]
  · intro C p k r
    change portMotion g.F.board.toRack z p k ≤ _
    have le := a.input_calm j gs (by growth [m]) h.calm H p k r
    push_cast
    rw [add_mul, one_mul]
    growth [m, le, echo.port p k]
  · intro l low
    push_cast
    rw [add_mul, one_mul]
    exact (echo.lo low).trans (by gcongr; exact h.lo low)

def start (o : Organ g) (x : g.F.board.Flag o.Y) : o.Stop :=
  ⟨o.Y, .refl _, x, 0⟩

variable {s : Scale} {S : Set Nat.Primes} (m : 1024 ≤ s.M) (j : o.Sound s S)
variable (gs : g.F.SlotLaw)

include gs in
private lemma played (t : ℝ) :
    dist (g.F.board.play (o.T.heat o.Y t)) 0 ^ 2 = t^2 * o.T.mass o.Y := by
  rw [← g.F.board.play_zero, Screen.dist_play, gs.board_rank, one_mul]
  exact (o.T.hum_heat ..).dist_sq

variable {x : g.F.board.Flag o.Y}
variable (hx : dist x (g.F.board.play (o.seed s)) ≤ 1/s.M^1005)
include m j gs hx

private lemma err {t : ℝ} (ht : t^2 = 1) :
    pairing (g.F.board.play (o.seed s)) (g.F.board.play (o.T.heat o.Y t)) -
      pairing x (g.F.board.play (o.T.heat o.Y t)) ≤ 1/s.M^1000 := by
  refine (abs_le.mp (abs_pairing_sub_le ..)).2.trans ?_
  rw [dist_comm _ x]
  have d := played (o := o) gs t
  rw [ht, one_mul] at d
  growth [m, j.small_Y, d, hx, dist_nonneg (x := x) (y := g.F.board.play (o.seed s))]

private lemma start_meter : (start o x).meter ≤ 1/s.M := by
  have z := toll_seed o.T g.F.board (.refl o.Y) (s.M^100+1)
  change toll o.T g.F.board (.refl o.Y) x ≤ _
  simp only [toll, debit, o.T.tag_refl, ← Score2.pairing_eq] at z ⊢
  have a := err m j gs hx (t := 1) (by norm_num)
  have b := err m j gs hx (t := -1) (by norm_num)
  unfold seed at a b
  have d : 1/s.M^1000 + 1/s.M^1000 ≤ 1/s.M := by growth [m]
  linarith only [a,b,d,z]

private lemma start_lo (l) : (start o x).lo l ≤ 1/s.M^500 := by
  let X := g.low x l
  let k := o.pluckAt (.refl o.Y)
  let u := X.base o.d
  let v := X.play (g.S.screen.adjoin (o.seed s) o.d)
  have h : X.Sound := g.scene_sound gs _
  have f : X.act k v = v := act_fixed h k _ j.seed_fix
  have d : dist u v ≤ 1/s.M^1005 := (base_compare gs ..).trans hx
  change dist u (X.act k u) ≤ _
  refine (dist_triangle _ v _).trans ?_
  have g : dist v (X.act k u) = dist u v := by
    conv_lhs => lhs; rw [← f]
    rw [h.dist_act, dist_comm]
  growth [m, d, g]

lemma start_pedal {b} (ha : s.Activated g b x) : (start o x).Pedal s b 0 := by
  refine ⟨?_, ?_, Backdrop.zero _, ?_, ?_, start_meter m j gs hx, ?_, ?_⟩
  · simpa using! ha
  · simpa using! j.small_Y
  · exact ⟨0, by simp, Hum.zero (by simp)⟩
  · simp only [energy, start, Screen.play_zero, Nat.cast_zero, zero_mul, add_zero]
    change dist x 0 ^ 2 ≤ _
    have hv : dist (g.F.board.play (o.seed s)) 0 ^ 2 = _ := played (o := o) gs (s.M^100+1)
    growth [m, hv, hx, j.small_Y, dist_nonneg (x := x) (y := 0),
      dist_triangle x (g.F.board.play (o.seed s)) 0]
  · have v : Calm _ _ (g.F.board.play (o.seed s)) _ :=
      (j.calm_Y (s.M^100+1) (by growth [m])).play g.F.board
    exact (v.move hx).mono (by growth [m])
  · intro l _
    simpa using start_lo m j gs hx l

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Organ.Stop
