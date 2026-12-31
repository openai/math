module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public import OAI.Optimization.Langlands.Thermal.Dynamics
public import OAI.NumberTheory.Langlands.Majorant
public import OAI.NumberTheory.Langlands.ScoreDegree
public import OAI.NumberTheory.Langlands.Score.PairLayer
public import OAI.NumberTheory.Langlands.RankHomScore

/-!
# Cut response dominates the leg pairing
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}
variable {P : Probe C} {W : Lens C} {c d : ℝ} {T T' : Score P.L}

private theorem secant {g f : ℝ → ℝ} (hg : Antitone g)
    (h : ∀ a b : ℝ, a ≤ b → (b-a)*g b ≤ f a - f b) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Set.Icc a b, g t) ≤ f a - f b := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have step (n : ℕ) (x y : ℝ) (e : x ≤ y) :
      (∫ t in x..y, g t) ≤ f x - f y + (1/2)^n*((y-x)*(g x-g y)) := by
    induction n generalizing x y with
    | zero =>
      have bnd : (∫ t in x..y, g t) ≤ (∫ _ in x..y, g x) :=
        intervalIntegral.integral_mono_on e (hg.intervalIntegrable) intervalIntegrable_const
          fun t ht => hg ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at bnd
      rw [pow_zero]
      linarith [h x y e]
    | succ n ih =>
      let z := (x+y)/2
      rw [pow_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (b := z) hg.intervalIntegrable hg.intervalIntegrable]
      apply (add_le_add (ih x z (by dsimp [z]; linarith))
        (ih z y (by dsimp [z]; linarith))).trans_eq
      dsimp [z]
      ring
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (show (1:ℝ)/2 < 1 by norm_num)).mul_const ((b-a)*(g a-g b)) |>.const_add (f a - f b)
  rw [zero_mul, add_zero] at lim
  exact ge_of_tendsto' lim (fun n => step n a b hab)

/-- Compact layer formula. -/
theorem layer_eq {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {F : Score L} {b : ℝ} (hb : 0 ≤ b) (h : F.InRange (-b) b) (x : L) :
    F.pair (.ind x) = (∫ t in Set.Icc (-b) b, rk (x ⊓ F.ge t)) - b * rk x := by
  classical
  have hx : Antitone fun t => rk (x ⊓ F.ge t) :=
    fun _ _ e => rk_mono (inf_le_inf_left _ (F.ge_antitone e))
  rw [(Score.pair_ind_by_layer h.l2.l1 x).2, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Icc (-b) b)]
  · have ind (t : ℝ) : (if t ≤ 0 then rk x else 0) =
        (Set.Iic 0).indicator (fun _ => rk x) t := by simp [Set.indicator]
    simp_rw [ind]
    have ic : Set.Icc (-b) b ∩ Set.Iic 0 = Set.Icc (-b) 0 := by ext; simp; grind
    rw [integral_sub ((hx.antitoneOn _).integrableOn_isCompact isCompact_Icc)
      ((integrable_const _).indicator measurableSet_Iic),
      setIntegral_indicator measurableSet_Iic, ic, setIntegral_const, Real.volume_real_Icc]
    simp [hb]
  · intro t ht
    have e : t < -b ∨ b < t := by simp [Set.mem_Icc] at ht; grind
    rcases e with h₁|h₁
    · simp [h.ge_eq_top h₁.le, show t ≤ 0 by linarith]
    · simp [h.ge_eq_bot h₁, show ¬t ≤ 0 by linarith]

namespace Pulse

open Probability.Langlands

variable (s : Pulse P W)

/-- Positive part of response increment at strike z (cumulative). -/
private def posPart (c : ℝ) (l : C.Leg) (T : Score P.L) (z : ℝ) (x : W.K) : ℝ :=
  s.p c l T x - s.p c l (T ⊓ .constant z) x

theorem p_bot (hc : 0 < c) (l) (h : T.Bounded) : s.p c l T ⊥ = 0 := by
  simpa using s.rect hc l h ⊥

theorem p_top (hc : 0 < c) (l) (h : T.Bounded) :
    s.p c l T ⊤ = W.ν l ⊤ * T.mean := by simpa using s.rect hc l h ⊤

private theorem split (hc : 0 < c) (l) (h : T.Bounded) (z : ℝ) :
    let f := s.posPart c l T z
    let g x := f x - s.p c l T x + z * W.ν l x
    f ⊥ = 0 ∧ f ⊤ = W.ν l ⊤ * callPayoff T.law z ∧ Monotone f ∧ g ⊥ = 0 ∧ Monotone g := by
  have hz := Score.bounded_constant (L := P.L) z
  have hi := h.inf hz
  dsimp only [posPart]
  rw [s.p_bot hc l h, s.p_bot hc l hi, s.p_top hc l h, s.p_top hc l hi, W.bot,
    Score.mean_inf_eq h.l2.l1]
  refine ⟨by simp, by ring, fun x y e => ?_, by simp, fun x y e => ?_⟩
  · unfold posPart
    linarith [s.inc hc l hi h inf_le_left e]
  · have k := s.inc hc l hi hz inf_le_right e
    rw [s.const hc, s.const hc] at k
    linarith

theorem inc_upper (hc : 0 < c) (l) (h : T.Bounded) {x y} (e : x ≤ y) (z : ℝ) :
    s.p c l T y - s.p c l T x - z * (W.ν l y - W.ν l x)
      ≤ W.ν l ⊤ * callPayoff T.law z := by
  obtain ⟨f0, f1, m, _, n⟩ := s.split hc l h z
  have k := n e
  dsimp only at k
  linarith [m (show ⊥ ≤ x from bot_le), m (show y ≤ ⊤ from le_top)]

theorem inc_lower (hc : 0 < c) (l) (h : T.Bounded) {x y} (e : x ≤ y) (z : ℝ) :
    z * (W.ν l y - W.ν l x) - (s.p c l T y - s.p c l T x)
      ≤ W.ν l ⊤ * (callPayoff T.law z + z - T.mean) := by
  obtain ⟨_, f1, m, g0, n⟩ := s.split hc l h z
  have u := n (show ⊥ ≤ x from bot_le)
  have v := n (show y ≤ ⊤ from le_top)
  dsimp only at u v
  rw [s.p_top hc l h] at v
  linarith [m e]

theorem ceiling (hc : 0 < c) (l) (h : T.Bounded) (x z) :
    s.p c l T x - z * W.ν l x ≤ W.ν l ⊤ * callPayoff T.law z := by
  simpa [W.bot, s.p_bot hc l h] using s.inc_upper hc l h (show ⊥ ≤ x from bot_le) z

private theorem local_inc (hc : 0 < c) (l) (h : T.Bounded) {z x y}
    (e : x ≤ y) (hy : y ≤ s.e (T.ge z)) :
    z * (W.ν l y - W.ν l x) ≤ s.p c l T y - s.p c l T x := by
  obtain ⟨_, f1, m, g0, n⟩ := s.split hc l h z
  have u := n (show ⊥ ≤ x from bot_le)
  have v := n hy
  dsimp only at u v
  rw [s.rect hc l h, s.product, Score.pair_ind_ge h.l2.l1] at v
  linarith [m e, m (show s.e (T.ge z) ≤ ⊤ from le_top)]

/-- ν-leg pair with cut. -/
def q (b : ℝ) (l : C.Leg) (T : Score P.L) (x : W.K) : ℝ :=
  (∫ z in Set.Icc (-b) b, W.ν l (x ⊓ s.e (T.ge z))) - b * W.ν l x

theorem q_root {b} (hb : 0 ≤ b) (h : T.InRange (-b) b) (x) :
    s.q b none T x = (s.e.mapScore T).pair (.ind x) := by
  simpa [q, W.root] using (layer_eq hb (h.mapScore s.e) x).symm

theorem q_anti (l) (T : Score P.L) (x : W.K) :
    Antitone fun z => W.ν l (x ⊓ s.e (T.ge z)) :=
  fun _ _ e => W.mono l (inf_le_inf_left _ (s.e.monotone (T.ge_antitone e)))

theorem q_integrable (l) (T : Score P.L) (x) (b : ℝ) :
    IntegrableOn (fun z => W.ν l (x ⊓ s.e (T.ge z))) (Set.Icc (-b) b) :=
  ((s.q_anti l T x).antitoneOn _).integrableOn_isCompact isCompact_Icc

theorem q_average {b} (hb : 0 ≤ b) (h : T.InRange (-b) b) (x) :
    𝔼 i, s.q b (some i) T x = (s.e.mapScore T).pair (.ind x) := by
  rw [← s.q_root hb h]
  unfold q
  rw [Finset.expect_sub_distrib, ← Finset.mul_expect,
    ← integral_av (fun i => s.q_integrable (some i) T x b)]
  simp_rw [W.balance, W.root]

theorem q_le (hc : 0 < c) {b} (hb : 0 ≤ b) (l) (h : T.InRange (-b) b) (x) :
    s.q b l T x ≤ s.p c l T x := by
  let u z := x ⊓ s.e (T.ge z)
  let f z := s.p c l T (u z) - z * W.ν l (u z)
  have e0 : u (-b) = x := by simp [u, h.ge_eq_top le_rfl]
  have e1 := s.local_inc hc l h.bounded (show ⊥ ≤ u b from bot_le) inf_le_right
  rw [s.p_bot hc l h.bounded, W.bot] at e1
  unfold q
  rw [sub_le_iff_le_add]
  refine (secant (f := f) (s.q_anti l T x) ?_ (by linarith)).trans ?_
  swap
  · dsimp only [f]
    rw [e0]
    linarith
  intro z w e
  change (w-z) * W.ν l (u w) ≤ _
  dsimp only [f]
  have e2 : u w ≤ u z := inf_le_inf_left _ (s.e.monotone (T.ge_antitone e))
  linarith [s.local_inc hc l h.bounded e2 (z := z) inf_le_right]

theorem root_floor (hc : 0 < c) (h : T.Bounded) (x) :
    (s.e.mapScore T).pair (.ind x) ≤ s.p c none T x := by
  obtain ⟨_, hb, ht⟩ := h.exists_inRange
  rw [← s.q_root hb ht]
  exact s.q_le hc hb _ ht x

theorem average_floor (hc : 0 < c) (h : T.Bounded) (x) :
    (s.e.mapScore T).pair (.ind x) ≤ 𝔼 i, s.p c (some i) T x := by
  obtain ⟨_, hb, ht⟩ := h.exists_inRange
  rw [← s.q_average hb ht]
  exact av_mono fun _ => s.q_le hc hb _ ht x

end Pulse
end OAI.Optimization.Langlands.Thermal
