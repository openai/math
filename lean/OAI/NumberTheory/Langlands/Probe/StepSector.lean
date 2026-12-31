module

public import OAI.NumberTheory.Langlands.Probe.TowerAPI
public import OAI.NumberTheory.Langlands.Probe.AscentAPI
import OAI.NumberTheory.Langlands.Probe.Steps.StepCuts
import OAI.NumberTheory.Langlands.PriceSector

/-!
# Sector rule and completion of the inverse-limit construction

In a narrow band `(p,q]`, charge has strictly positive imaginary
part about `p` (for nonzero objects). It is the limit of charges of rung
upper pieces. Crucially, their imaginary parts about `p` are *nondecreasing*:
it suffices to compare first and second rungs at each level; one downward
step still leaves both upper pieces strictly above `p`. Some rung is
nonzero as the limiting charge is nonzero (narrow sector at any level,
projection detects zero).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Steps

open CategoryTheory Limits TriCat Filter Topology Splinter

variable {C : TriCat.{0}} {T : Tower C}

private def Z (s : Steps T) (X : C) : ℂ := (s.P 0).Z (T.atObj 0 X)

private lemma z_level (s : Steps T) (i : ℕ) (X : C) :
    (s.P i).Z (T.atObj i X) = Z s X := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← s.charge]
    exact ((s.P i).Z_iso (T.conn i X)).trans ih

private lemma add (s : Steps T) : IsCharge (Z s) :=
  fun _ _ _ e => (s.P 0).add (e.map (T.r_exact 0))

private def headZ (s : Steps T) (p : ℝ) (X : C) (n : ℕ) : ℂ :=
  (s.P n).Z (s.rung p X n 0).A

private lemma headZ_eq (s : Steps T) (p : ℝ) (X : C) (i n : ℕ) :
    (s.P i).Z (s.rung p X i n).A = headZ s p X (n+i) := by
  induction n generalizing i with
  | zero => rw [zero_add]; rfl
  | succ n ih => rw [z_rung_succ, ih, Nat.succ_add, Nat.add_succ]

private lemma headZ_mono (s : Steps T) (p : ℝ) (X : C) :
    Monotone (fun n => turnIm p (headZ s p X n)) := by
  refine monotone_nat_of_le_succ fun i => ?_
  have ha : (s.rung p X i 0).Band (s.P i) p (p + s.ε i) :=
    (s.rung0_band p X i).mono (by linarith [s.pos i]) le_rfl
  have hb : (s.rung p X i 1).Band (s.P i) p (p + s.ε i) := by
    refine ⟨?_, (s.rung_band p X i 1).2⟩
    rw [rung_succ]
    exact (s.P i).high_mono ((s.strict i).high (s.rung0_band p X (i+1)).1)
      (by linarith [s.pos i, s.step i])
  have le := ha.deg_le hb (by linarith [s.small i]) (s.rung_mono p X i 0)
  unfold deg at le
  rw [z_rung_succ] at le
  exact le

private lemma ε_lim (s : Steps T) : Tendsto s.ε atTop (𝓝 0) := by
  have e : s.ε = (fun n => s.ε 0 * (1/2)^n) := by
    funext n
    induction n with
    | zero => simp
    | succ n ih => rw [s.step, ih, pow_succ]; ring
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ)/2)
    (by norm_num) (by norm_num)).const_mul (s.ε 0)
  rw [mul_zero] at h
  rw [e]
  exact h

variable (a : AscentAPI) (m : T.Milnor) {s : Steps T} {p q : ℝ} {X : C}
include a m

private lemma upper (w : q ≤ p + 1/2) (h : s.High p X) (l : s.Low q X) :
    turnIm q (Z s X) ≤ 0 := by
  have e : Tendsto (fun i => q + s.ε i) atTop (𝓝 q) := by
    simpa using (ε_lim s).const_add q
  have k := (continuous_turnIm.tendsto (q, Z s X)).comp (e.prodMk_nhds tendsto_const_nhds)
  apply le_of_tendsto' k
  intro i
  change turnIm (q + s.ε i) (Z s X) ≤ 0
  rw [← z_level s i]
  exact (s.P i).turnIm_nonpos
    ⟨(s.P i).high_mono (h.phase a m i) (by linarith [s.small i]), l i⟩

private lemma headZ_lim (h : s.High p X) :
    Tendsto (headZ s p X) atTop (𝓝 (Z s X)) := by
  obtain ⟨w, hw⟩ := s.glue a m p X
  obtain ⟨e⟩ := hw.iso a m h
  have t := (hw 0).lim
  change Tendsto _ _ (𝓝 ((s.P 0).Z (T.atObj 0 w.A))) at t
  simp only [headZ_eq, Nat.add_zero] at t
  rw [← (add s).iso e]
  exact t

private lemma lower (pq : p < q) (w : q ≤ p + 1/2)
    (h : s.High p X) (l : s.Low q X) (z : Z s X ≠ 0) :
    0 < turnIm p (Z s X) := by
  obtain ⟨i, hi⟩ := ((headZ_lim a m h).eventually (eventually_ne_nhds z)).exists
  have pos : 0 < turnIm p (headZ s p X i) := by
    have b := s.rung0_band p X i
    have u := (s.P i).low_left (s.rung p X i 0).tri.ext (l i) b.2 (by linarith)
    exact (s.P i).turnIm_pos (by linarith [s.small i])
      ⟨(s.P i).high_mono b.1 (by linarith [s.pos i]), u⟩
      (fun e => hi ((s.P i).Z_zero e))
  refine pos.trans_le ?_
  exact ge_of_tendsto (((turnImCLM p).continuous.tendsto _).comp (headZ_lim a m h))
    ((eventually_ge_atTop i).mono (fun _ le => headZ_mono s p X le))

private lemma angles (s : Steps T) : (s.cuts a m).HasAngles (Z s) := by
  apply (s.cuts a m).hasAngles_of_local (add s) (δ := 1/2) (by norm_num)
  rintro p q X pq w ⟨h, l⟩ nz
  change s.High p X at h
  change s.Low q X at l
  have k : 0 < ‖Z s X‖ := by
    obtain ⟨_, _, k, _⟩ := (s.P 0).sector_le (by linarith [s.small 0])
      ⟨h.phase a m 0, l 0⟩ (fun e => nz (s.det m e))
    exact k
  obtain ⟨r, hr, e⟩ := exists_onRay_of_turnIm_pos_nonpos pq
    (lower a m pq w h l (norm_pos_iff.mp k)) (upper a m w h l)
  exact ⟨r, hr, k, e⟩

end OAI.NumberTheory.Langlands.Probe.Steps

namespace OAI.NumberTheory.Langlands.Probe

open Steps

theorem tower_of_ascent (a : AscentAPI) : TowerAPI := by
  intro C T m s
  refine ⟨(s.cuts a m).toPrice _ (add s) (angles a m s), z_level s, fun i => ?_⟩
  exact ⟨fun _ _ h => High.phase a m h i, fun _ _ h => h i⟩

end OAI.NumberTheory.Langlands.Probe
