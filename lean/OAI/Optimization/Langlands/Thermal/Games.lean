module

public import OAI.Optimization.Langlands.Thermal.Arena
import OAI.Optimization.Langlands.Thermal.HeatGrade
import OAI.Optimization.Langlands.Thermal.HeatUpper
import OAI.Optimization.Langlands.Thermal.HeatEmbed
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Maximizing game

Choose admissible words with nearly maximal heat net of clock cost.
The heat estimate ensures there is time left to play. Grade these words
by finite price meshes to produce the states of the game.
-/

noncomputable section

universe u

namespace OAI.Optimization.Langlands.Thermal

variable {C : Climate} {P : Probe.{u} C}

namespace Pots

open NumberTheory.Langlands

open Real (exp)

structure Tower (P : Probe.{u} C) where
  M : ℕ → Type u
  [lat : ∀ n, CompleteLattice (M n)]
  [ranked : ∀ n, Ranked (M n)]
  [ok : ∀ n, CutOK (M n)]
  step (n) : IndepPair (M n) P.L (M (n+1))
  W : (v : List ℝ) → Legs C (M v.length)
  nil : (W []).heat = 1
  cons (s v) : W (s::v) = (W v).tensor (step v.length) (P.legs.scale s)
  η : ℝ
  pos : 0 < η
  one : η ≤ 1
  bound (v) : (∀ t ∈ v, t ∈ Set.Icc 0 η) → clock v ≤ horizon C.P →
    ∃ (Y : Score (M v.length)) (hY : Y.Bounded),
      (∀ i, (W v).X (some i) ≤ Y) ∧ ((W v).fuse hY).heat ≤ exp (clock v / 2 + C.p)

attribute [instance] Tower.lat Tower.ranked Tower.ok

theorem exists_tower (t : P.Tested) : Nonempty (Tower P) := by
  obtain ⟨M, _, _, _, step, test⟩ := t
  obtain ⟨η, hη, h⟩ := test.heat
  let W (v : List ℝ) : Legs C (M v.length) := {
    X l := word step (P.G l) v
    bounded l := by
      induction v with
      | nil => exact Score.bounded_zero
      | cons s v ih => rw [word]; exact ih.tensor _ ((P.bounded _).scale s)
  }
  refine ⟨{
    M := M
    step := step
    W := W
    nil := ((W []).heat_of_zero (fun _ => rfl)).trans test.norm_zero
    cons := fun s v => Legs.ext (funext fun l => by simp only [W, word]; rfl)
    η := min η 1
    pos := lt_min hη one_pos
    one := min_le_right ..
    bound := ?_
  }⟩
  intro v hv e
  let Y := roof (W v).X
  have le (i) : (W v).X (some i) ≤ Y :=
    Finset.le_sup' (fun i => (W v).X (some i)) (Finset.mem_univ _)
  obtain ⟨b, _, hb⟩ := range_all (W v).bounded
  have range : Y.InRange (-b) b :=
    ⟨(hb _).1.trans (le 0), Finset.sup'_le _ _ fun i _ => (hb _).2⟩
  refine ⟨Y, range.bounded, le, ((W v).fuse_heat_le_action range.bounded).trans ?_⟩
  exact h v (fun t ht => ⟨(hv t ht).1, (hv t ht).2.trans (min_le_left ..)⟩) e

namespace Tower

variable (T : Tower P)

def Valid (v : List ℝ) : Prop :=
  (∀ t ∈ v, t ∈ Set.Icc 0 T.η) ∧ clock v ≤ horizon C.P

def High (v : List ℝ) (z : ℝ) : Prop :=
  exp ((1/2+C.ε)*clock v + z) ≤ (T.W v).heat

def levels : Set ℝ := {z | ∃ v, T.Valid v ∧ T.High v z}

def pot : ℝ := sSup T.levels

variable {T} {v : List ℝ} {z w : ℝ}

theorem cons_clock (s : ℝ) (v : List ℝ) : clock (s::v) = s^2 + clock v := rfl

theorem clock_nonneg (v : List ℝ) : 0 ≤ clock v := by
  induction v with
  | nil => exact le_rfl
  | cons s v h => rw [cons_clock]; positivity

theorem high_bound (e : T.Valid v) (h : T.High v z) :
    C.ε * clock v + z ≤ C.p := by
  obtain ⟨Y, hY, hy, bd⟩ := T.bound v e.1 e.2
  have hh := Real.exp_le_exp.mp (le_trans h (((T.W v).heat_le_fuse hY hy).trans bd))
  linarith

theorem bdd (T : Tower P) : BddAbove T.levels := by
  use C.p
  rintro z ⟨v, e, h⟩
  linarith [high_bound e h, mul_nonneg C.εpos.le (clock_nonneg v)]

theorem zero_mem (T : Tower P) : 0 ∈ T.levels :=
  ⟨[], ⟨by simp, show 0 ≤ horizon C.P by unfold horizon; positivity⟩,
    by simp [High, clock, T.nil]⟩

theorem pot_nonneg (T : Tower P) : 0 ≤ T.pot := le_csSup T.bdd T.zero_mem

theorem pot_bound (e : T.Valid v) :
    (T.W v).heat ≤ exp ((1/2+C.ε)*clock v + T.pot) := by
  rcases le_or_gt (T.W v).heat 0 with h|h
  · exact h.trans (Real.exp_pos _).le
  rw [← Real.log_le_iff_le_exp h, ← sub_le_iff_le_add']
  refine le_csSup T.bdd ⟨v, e, ?_⟩
  rw [High, add_sub_cancel, Real.exp_log h]

theorem more (hw : w ≤ 1) (e : T.Valid v) (h : T.High v (T.pot-w))
    {s} (hs : s ∈ Set.Icc 0 T.η) : T.Valid (s::v) := by
  refine ⟨by simpa using And.intro hs e.1, ?_⟩
  rw [cons_clock]
  apply le_of_mul_le_mul_left _ C.εpos
  rw [C.ε_horizon, mul_add]
  have e1 : C.ε ≤ 1 := by
    rw [C.ε_eq]
    exact (one_div_le_one_div_of_le one_pos (one_le_pow₀ C.one)).trans (by norm_num)
  have s1 : s^2 ≤ 1 := by nlinarith [hs.1, hs.2.trans T.one]
  have p10 := C.high (show 1 < 10 by decide)
  rw [pow_one] at p10
  linarith [high_bound e h, T.pot_nonneg, C.one, (mul_le_of_le_one_left (sq_nonneg _) e1).trans s1]

structure Position (T : Tower P) (w : ℝ) where
  v : List ℝ
  valid : T.Valid v
  high : T.High v (T.pot-w)
  n : ℕ
  u : FlagChain (T.M v.length) n
  s : Fin (n+1) → ℝ
  mesh : (T.W v).Mesh w u s
  q : ℝ
  unit : exp q * (T.W v).root u s = 1

theorem live (T : Tower P) (hw : 0 < w) : Nonempty (Position T w) := by
  obtain ⟨z, ⟨v, e, h⟩, hz⟩ := exists_lt_of_lt_csSup
    (s := T.levels) ⟨0, T.zero_mem⟩ (show T.pot-w < T.pot by linarith)
  obtain ⟨n, u, s, m⟩ := (T.W v).mesh_exists hw
  have pos : 0 < (T.W v).root u s :=
    (lt_of_lt_of_le (Real.exp_pos _) h).trans_le (m.heat_le hw.le)
  refine ⟨⟨v, e, le_trans (Real.exp_le_exp.mpr (by linarith)) h, n, u, s, m,
    -Real.log ((T.W v).root u s), ?_⟩⟩
  rw [Real.exp_neg, Real.exp_log pos, inv_mul_cancel₀ pos.ne']

namespace Position

variable (p : Position T w)

def court : Court.{u} C where
  L := ∀ i, p.u.Cell i
  F := (T.W p.v).grade p.u p.s p.q

theorem q_bound (hw : 0 ≤ w) :
    p.q + ((1/2+C.ε)*clock p.v + (T.pot-w)) ≤ 0 := by
  rw [← Real.exp_le_exp, Real.exp_zero, Real.exp_add]
  refine le_trans ?_ p.unit.le
  exact mul_le_mul_of_nonneg_left (le_trans p.high (p.mesh.heat_le hw)) (Real.exp_pos _).le

theorem balanced (hw : w ∈ Set.Ioc 0 1) : p.court.F.Balanced w := by
  obtain ⟨Y, hY, hy, bd⟩ := T.bound p.v p.valid.1 p.valid.2
  refine p.mesh.grade_balanced p.q p.unit hY hy
    ((mul_le_mul_of_nonneg_left bd (Real.exp_pos p.q).le).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [hw.2, p.q_bound hw.1.le, T.pot_nonneg, mul_nonneg C.εpos.le (clock_nonneg p.v)]

theorem advance (hw : w ∈ Set.Ioc 0 1) :
    ∃ p' : Position T w, Nonempty (Play P T.η w p.court p'.court) := by
  let e := T.step p.v.length
  let f := e.leftHom
  let u := Legs.leftGrade e p.u
  have sc : f.scale = 1 := P.norm
  have X (l) : (T.W (0::p.v)).X l = f.mapScore ((T.W p.v).X l) := by
    rw [T.cons]
    change e.tensor _ ((P.G l).scale 0) = _
    rw [Score.scale_zero, IndepPair.tensor_zero]
  let p' : Position T w := {
    v := 0 :: p.v
    valid := more hw.2 p.valid p.high ⟨le_rfl, T.pos.le⟩
    high := by
      rw [High, Legs.transport_heat f sc X, cons_clock]
      simpa [High] using p.high
    n := p.n
    u := u
    s := p.s
    mesh := ⟨fun i => (p.mesh.wins i).transport f sc X, p.mesh.step⟩
    q := p.q
    unit := by
      have eq : (T.W (0::p.v)).root u p.s = (T.W p.v).root p.u p.s := by
        unfold Legs.root
        refine Finset.sum_congr rfl fun i _ => congrArg (HMul.hMul _) ?_
        exact congrArg₂ (· - ·) (Legs.transport_μ f sc X _ _) (Legs.transport_μ f sc X _ _)
      rw [eq, p.unit]
  }
  let d : IndepPair p.court.L P.L p'.court.L := Legs.leftPair e p.u
  have tensor (t) :
      p.court.F.tensor d (P.legs.scale t) = (T.W (t::p.v)).grade u p.s p.q := by
    rw [T.cons]
    exact Legs.tensor_grade (T.W p.v) e p.u p.s p.q (P.legs.scale t)
  refine ⟨p', ⟨d, (tensor 0).symm, ?_⟩⟩
  intro t ht
  rw [tensor]
  refine (Legs.grade_heat ..).trans ?_
  refine (mul_le_mul_of_nonneg_left (pot_bound (more hw.2 p.valid p.high ht))
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, cons_clock]
  linarith [p.q_bound hw.1.le]

end Position

theorem games (T : Tower P) : P.Games := by
  refine ⟨T.η, T.pos, fun w hw => ?_⟩
  obtain ⟨p⟩ := T.live hw.1
  exact ⟨{
    states := Set.range (fun q : T.Position w => q.court)
    live := ⟨p.court, p, rfl⟩
    balanced := by
      rintro _ ⟨q, rfl⟩
      exact q.balanced hw
    play := by
      rintro _ ⟨q, rfl⟩
      obtain ⟨q', h⟩ := q.advance hw
      exact ⟨_, ⟨q', rfl⟩, h⟩
  }⟩

end Tower

end Pots

public theorem game_theorem : GameTheorem.{u} := by
  intro C P t
  obtain ⟨T⟩ := Pots.exists_tower t
  exact T.games

end OAI.Optimization.Langlands.Thermal

