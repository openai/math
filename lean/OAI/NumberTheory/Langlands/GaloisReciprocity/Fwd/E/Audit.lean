module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Station.Book
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Ask

/-! Energy audit of the high stage; ledger update at one station. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

/-! Weighted identities -/

section Total

variable {ι : Type} [Fintype ι]

def Total (w f : ι → ℝ) (x : ℝ) := x = ∑ i, w i * f i

namespace Total

variable {w f g : ι → ℝ} {x y : ℝ}

lemma add (h : Total w f x) (k : Total w g y) :
    Total w (fun i => f i + g i) (x+y) := by
  simp only [Total, mul_add, Finset.sum_add_distrib]
  rw [h,k]

lemma sub (h : Total w f x) (k : Total w g y) :
    Total w (fun i => f i - g i) (x-y) := by
  simp only [Total, mul_sub, Finset.sum_sub_distrib]
  rw [h,k]

lemma mul (h : Total w f x) (a : ℝ) : Total w (fun i => f i * a) (x*a) := by
  simp only [Total, ← mul_assoc, ← Finset.sum_mul]
  rw [h]

lemma left (h : Total w f x) (a : ℝ) : Total w (fun i => a * f i) (a*x) := by
  simpa only [mul_comm a] using h.mul a

lemma div (h : Total w f x) (a : ℝ) : Total w (fun i => f i / a) (x/a) := by
  simp only [div_eq_mul_inv]
  exact h.mul _

lemma le (h : Total w f x) (k : Total w g y) (hw : ∀ i, 0 ≤ w i)
    (hl : ∀ i, f i ≤ g i) : x ≤ y := by
  rw [h,k]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (hw i)

end Total
end Total

section Scene

variable {S : Static} {ι : Type} [Fintype ι] {A : Alphabet} {X : Scene S ι}
variable {C : Climate S} {W : Type} [Finite W] [CommRing W]
variable {υ : Type} [Fintype υ]

lemma total_rank (h : X.Sound) :
    Total X.wt (fun i => (X.pane i).rank) X.rank := h.rank_eq

lemma total_energy (h : X.Sound) (y : X.Flag A) :
    Total X.wt (fun i => dist ((X.res i).flag y) 0 ^ 2) (dist y 0 ^ 2) := by
  unfold Total
  rw [h.dist_sq_eq]
  simp only [Beam.flag_zero]

lemma total_charge (h : X.Sound) (C : Climate S) (p : Port (GroupLab W υ) A)
    (y : X.Flag A) :
    Total X.wt (fun i => charge C p (X.pane i) ((X.res i).flag y)) (charge C p X.toScreen y) := by
  unfold Total charge
  rw [h.pair_eq]
  simp only [Beam.flag_play]

variable [PriceAPI] [Nontrivial W]
variable (v : C.Valid) (p : Port (GroupLab W υ) A)
  (T : Stage S ι A) (h : T.Sound)
include v h

lemma audit (x : EN.State C.G (WordLab W)) (r : ι → υ → W) {R Δ : ℝ}
    (z : T.Flag (A.prod (WordLab W))) (hR : 0 < R) (hΔ : 0 ≤ Δ)
    (hz : ∀ i, (T.res i).flag z =
      strike C p (T.pane i) ((T.res i).flag T.point) x (r i) R Δ) :
    let d := T.rank * (Fintype.card υ : ℝ)
    let E := dist T.point 0 ^ 2 + T.rank * dist (gas W C x) 0 ^ 2
    let Q := charge C p T.toScreen T.point + ask C p .high T x r - E / (2 * R)
    Q - d * Δ ≤ charge C (keeps p) T.toScreen z ∧
      dist z 0 ^ 2 ≤ E - 2 * Δ * Q + d * Δ^2 := by
  have d := (total_rank h).mul (Fintype.card υ : ℝ)
  have E := (total_energy h T.point).add ((total_rank h).mul (dist (gas W C x) 0 ^ 2))
  have fee : Total T.wt _ _ := ask_eq C p .high T h x r
  have Q := ((total_charge h C p T.point).add fee).sub (E.div (2 * R))
  have hi (i) := (PriceAPI.get v p (T.pane i)).energy ((T.res i).flag T.point) x (r i) hR hΔ
  constructor
  · exact (Q.sub (d.mul Δ)).le (total_charge h C (keeps p) z)
      h.nonneg (fun i => by rw [hz]; exact (hi i).1)
  · exact (total_energy h z).le ((E.sub (Q.left (2 * Δ))).add (d.mul (Δ^2)))
      h.nonneg (fun i => by rw [hz]; exact (hi i).2)

lemma audit_seed {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (hy : T.point = T.play (C.tag p (t * temp W)))
    (x : EN.State C.G (WordLab W)) (r : ι → υ → W) :
    ask C p .low T (EN.warm x (-s)) r ≤ T.rank * (2 * dist (gas W C x) 0 ^ 2 / t) := by
  have fee : Total T.wt _ _ := ask_eq C p .low T h (EN.warm x (-s)) r
  apply fee.le ((total_rank h).mul _) h.nonneg
  intro i
  rw [hy, Beam.flag_play]
  exact (PriceAPI.get v p _).seed _ _ ht hs

end Scene

namespace Station

variable {e : Station P}

abbrev State.stage (y : e.State) (d B) := e.g.stage y.y (e.g.box d B)

/-- Charge on high-panel pulse before projection. -/
def State.highQ (y : e.State) (B a) :=
  charge e.c (keeps y.p) (y.stage .high B).toScreen ((y.pulse a).input y.y B)

namespace Healthy

variable (h : e.Healthy) (y : e.State)
include h

lemma stage_rank (d B) : (y.stage d B).rank = 1 := h.box_rank d B

lemma stage_sound (d B) : (y.stage d B).Sound := h.scene_sound _

lemma stage_energy (d B) : dist (y.stage d B).point 0 = dist y.y 0 :=
  (h.box_upright d B).dist_zero y.y

lemma stage_charge (d B) :
    y.q ≤ charge e.c y.p (y.stage d B).toScreen (y.stage d B).point :=
  (h.box_upright d B).le_pair_play _ _

lemma pulse_strike (B a) :
    let T := y.stage .high B
    ∀ i, (T.res i).flag ((y.pulse a).input y.y B)
      = strike e.c y.p (T.pane i) ((T.res i).flag T.point)
          (e.scalar 0 (-a)) (e.row .high i) e.cycle (P.Δ a) := by
  intro T i
  have u : T.Sound := h.stage_sound y .high B
  change (T.res i).flag ((y.pulse a).finish T.toScreen
    (T.base _) (T.act _ (T.base _))) = _
  rw [Pulse.finish, show (y.pulse a).fraction = 1 from rfl, interp_one,
    u.res_add, u.res_add, u.res_add, u.res_act, Stage.base, Beam.flag_adjoin,
    Beam.flag_play, Beam.flag_play, Beam.flag_play]
  rfl

variable [PriceAPI]

lemma update {n B a} (r : e.Ledger n y.q (dist y.y 0)) (ha : 0 ≤ a)
    (z : e.g.F.board.Flag (y.A.prod e.wire)) (hi : goal a + 3/e.H ≤ y.hi B a)
    (hu : y.highQ B a ≤ (y.next z).q + 1/e.H)
    (hv : dist z 0 ≤ dist ((y.pulse a).input y.y B) 0 + 1/e.H ^ 24) :
    e.Ledger (n+1) (y.next z).q (dist z 0) := by
  have := h.nt
  have g := audit h.valid y.p (y.stage .high B) (h.stage_sound ..)
    (e.scalar 0 (-a)) (e.row .high) _
    h.cycle_pos (P.Δ_pos a).le (h.pulse_strike y B a)
  rw [h.stage_rank, h.stage_energy, one_mul, one_mul] at g
  refine h.step_ledger r (h.q_le y) ha dist_nonneg ?_ ?_ g.1 g.2 hu hv
  · exact add_le_add le_rfl (pow_le_pow_left₀ dist_nonneg (h.gas_le ..) _)
  · exact sub_le_sub (add_le_add (h.stage_charge ..) hi) le_rfl

end Healthy

variable (e : Station P)

/-- Initial ideal flag. -/
def initial : e.g.S.Flag e.hidden :=
  e.c.tag (.refl _) (e.H ^ 4 * temp e.W)

@[instance_reducible]
def start (y : e.g.F.board.Flag e.hidden) : e.State := ⟨_, .refl _, y⟩

namespace Healthy

variable {e} (h : e.Healthy)
include h

lemma initial_le : dist e.initial 0 ≤ e.H ^ 5 := by
  have := h.nt
  rw [initial, tag_group_norm _ h.valid, abs_of_pos (pow_pos h.pos _)]
  exact (mul_le_mul_of_nonneg_left h.sqrt_dim (pow_nonneg h.pos.le _)).trans_eq (by ring)

variable [PriceAPI]

lemma initial_lo (L j s) (hs : 0 ≤ s) :
    (e.start (e.g.F.board.play e.initial)).lo L j s ≤ 2/e.H ^ 2 := by
  have := h.nt
  let y := e.start (e.g.F.board.play e.initial)
  have g := audit_seed h.valid y.p (y.stage .low L) (h.stage_sound ..)
    (pow_pos h.pos 4) hs (Beam.flag_play ..) (e.scalar j 0) (e.row .low)
  rw [h.stage_rank, one_mul] at g
  refine g.trans ?_
  calc _
    _ ≤ 2 * e.H ^ 2 / e.H ^ 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (h.gas_le ..) _) (by norm_num)) (pow_nonneg h.pos.le _)
    _ = _ := by
      have := h.pos
      field_simp

theorem book_zero {B y}
    (ha : e.Activated e.g B y)
    (hy : dist y (e.g.F.board.play e.initial) ≤ 1/e.H ^ 2) :
    e.Book B 0 (e.start y) := by
  have := h.nt
  refine ⟨h.zero_ledger dist_nonneg ?_ (h.q_le _), by simpa [start] using ha, ?_⟩
  · rw [add_comm]
    refine (dist_triangle y _ 0).trans (add_le_add
      (hy.trans ((div_le_one (pow_pos h.pos _)).mpr (h.unit 2))) ?_)
    rw [← Screen.play_zero, Screen.dist_play, h.sound.board_rank, one_mul]
    exact h.initial_le
  · intro L _ j _ s hs hs'
    rw [Nat.cast_zero, add_zero] at hs'
    let u := e.g.F.board.play e.initial
    have g : (e.start y).lo L j s - (e.start u).lo L j s ≤ 1/e.H ^ 2 := by
      refine ((abs_le.mp (abs_ask_sub_le (e.start y).p .low h.valid (h.scene_sound _)
        _ _ _ _ _)).2).trans ?_
      rw [dist_self, mul_zero, add_zero]
      exact ((h.box_upright .low L).dist_le y u).trans hy
    apply le_trans ((sub_le_iff_le_add.mp g).trans
      (add_le_add le_rfl (h.initial_lo _ _ _ hs)))
    apply le_trans _ (h.reserve_ge hs hs')
    rw [← add_div, div_le_div_iff₀ (pow_pos h.pos _) h.pos]
    linarith only [h.gain 1 2, h.pos]

end Healthy
end Station

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
