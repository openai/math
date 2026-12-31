module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Menu
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.PitchFee
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Safe

/-! Multi-pitch weather reading and deep-sheet price. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Probability.Langlands

open Physics Pitch _root_.Filter
open scoped _root_.Topology

variable {P : Seed} {I : Type} {U : UFrame I}

variable {n r : ℕ} (p : Nat.Primes) (σ : Fin r ↪ Fin n) (Q : Cov.Point (Fin n))

namespace Station.State

variable {e : Station P}

/-- Full low sheet, on pitches near the common deep pitch.
Pair with the plain cold endpoint. -/
def chord (y : e.State) (p : Nat.Primes) (σ : Fin r ↪ Fin n) (Q : Cov.Point (Fin n)) :
    Reading e.g y.A where
  B := e.extra n
  D := y.water n Q
  hot τ := y.hot σ (fun l => e.row .low (τ (e.deep p l)))
  cold _ := y.cold σ

variable (y : e.State)

lemma price_le [PriceAPI] (h : e.Healthy) (level : ∀ l, wireLevel n (σ l) = 2)
    {B : Box} {a : Aperture e.g B} (ha : a.Sound p) (l) :
    (y.chord p σ Q).price y.y a l ≤
      (∑ t : Fin r, (y.one (e.deep p t)).price y.y a l) +
      2 * (dist (y.water n Q) (y.water n 1) * √r) := by
  have h₁ := y.bound h (a.stage y.y) ha.sound σ Q
    (fun b t => e.row .low (a.rays l b (e.deep p t)))
  simp only [level] at h₁
  simp only [one_eq y h.toFit ha]
  exact h₁

private lemma water_safe (h : e.Healthy) (hn : n ≤ e.m) : e.Safe (y.water n Q) := by
  have hl : (n : ℝ) ≤ e.M := by unfold Scale.M; exact_mod_cast hn
  apply h.safe_gas
  apply (h.water_norm y n Q).trans
  have hs : √n ≤ e.H :=
    (Real.sqrt_le_sqrt hl).trans ((Real.sqrt_le_left h.large.pos.le).mpr
      (le_self_pow₀ h.large.one (by decide)) |>.trans h.M_le)
  calc
    _ ≤ 2 * (e.H * e.H) := by have := h.xm; have := h.pos; gcongr
    _ ≤ _ := by unfold cycle; linarith [h.gain 2 40,h.unit 2]

end Station.State

namespace Farm

variable {f : Farm P U}

lemma Healthy.tame_bath (h : f.Healthy) (y : f.State) :
    f.s.Tame (fun i => (y i).bath) :=
  h.tame_safe (h.ok.mono fun _ hi => Station.State.water_safe _ _ hi le_rfl)

lemma Healthy.chord_clear (h : f.Healthy) (y : f.State) :
    f.s.Clear (fun i => (y i).chord p σ Q) := by
  have hr : ∀ᶠ i in U.f, √r ≤ (f i).cycle := by
    filter_upwards [f.lim_H.eventually (eventually_ge_atTop (√r)),h.ok]
      with i hr hi using hr.trans hi.le_cycle
  constructor
  · apply h.tame_safe
    filter_upwards [h.ok,f.lim_m.eventually (eventually_ge_atTop n)] with i hi hn
    exact Station.State.water_safe _ _ hi hn
  · exact h.ok.mono fun i hi τ => (y i).opposed hi σ _
  · refine ⟨_,f.moderate_bound,fun _ => h.soft_safe ?_⟩
    filter_upwards [h.ok,hr] with i hi hr
    suffices ∀ v, (f i).Safe ((y i).hot σ v) from this _
    intro v
    obtain ⟨q,hq⟩ := (y i).as_tag σ v
    rw [hq]
    apply hi.safe_tag
    rwa [←hq,Station.State.hot_norm _ hi]
  · refine ⟨_,f.moderate_bound,fun _ => h.soft_safe ?_⟩
    filter_upwards [h.ok,hr] with i hi hr
    exact hi.safe_tag (((y i).cold_norm hi σ).le.trans hr)

variable [Noise.Thermal] [PriceAPI]

lemma Clear.valid {y : f.State} {k : f.Sky} (hc : Clear y k)
    (hf : f.Healthy) (hy : f.Tuned y) {w : Window} (hp : w.p ∈ P.sig.good)
    (level : ∀ l, wireLevel n (σ l) = 2) (a : Arc) :
    f.s.Valid (Frame.report (fun i => (y i).y) k (fun i => (y i).chord w.p σ Q) w a) := by
  apply hc.law.valid w (hf.good hp) _ (hf.chord_clear ..)
  have single := eventually_all.mpr (fun l : Fin r => hc.deep_one hf hy hp a l)
  unfold Frame.Cheap Frame.M
  ultra [hf.ok,hc.window hf.toFit hp,single,hf.water_shift y Q 1,
    f.lim_M.eventually (eventually_ge_atTop (r + √r))]
      with i hi wi gi ti mi
  apply ((y i).price_le w.p σ Q hi level (wi _) 0).trans
  let m := (f i).M
  calc
    _ ≤ (∑ _ : Fin r, m ^ 58) + 2 * (m * √r) := by
      apply add_le_add (Finset.sum_le_sum fun l _ => gi l)
      gcongr
    _ = r * m ^ 58 + 2 * (m * √r) := by simp
    _ ≤ m * m ^ 58 + 2 * (m * m) := by
      change r + √r ≤ m at mi
      have : 0 < m := hi.large.pos
      gcongr
      · exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans mi
      · exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans mi
    _ ≤ m ^ 60 := by
      dsimp [m]
      linarith only [hi.large.grows 59 60,hi.large.grows 2 60,hi.large.big 60]

end Farm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
