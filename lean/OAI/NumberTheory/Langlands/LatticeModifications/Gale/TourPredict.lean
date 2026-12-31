module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourEngine

/-!
# Gale core: predicting the forecast

Take a limit over frames for a fixed-width experiment. For the
weak PSH test we isolate `ArcSound` (PSH of the limit on an engine arc).
For changing weights we use the linear bound on voltages in form
`MeterAPI`.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Filter Set Real

variable {p : Nat.Primes} {ι : Type} [Fintype ι]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}
  {J : ι → LeafJob S.chassis}

open Rates

/-- Nearby weight action on tested voltages. -/
structure Tracks (v : Venue l y) (w w' : Arrays S Z) (ε : ℝ) : Prop where
  volt {P N} (hp : 0 ≤ P) {c : Camp v Z} (hc : c.Good P N) (d : c.D) :
    |cost w (c.volt d) - cost w' (c.volt d)| ≤ ε * P
  trace {P N r} (hr : 0 ≤ r) {c : Camp v Z} (hc : c.Good P N)
      (X : Sheet p) {f ξ} (ha : c.Accent X P r N f ξ) (z : X.Pt) :
    |cost w (ξ z) - cost w' (ξ z)| ≤ ε * r

class MeterAPI : Prop where
  tracks {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {p : Nat.Primes} (l : S.Scope p) (y : ℕ → S.QuakeShape) (Z : Finset ℕ)
      (ε : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (v : Venue l y) (w w' : Arrays S Z),
      dist w w' ≤ η → Tracks v w w' ε

namespace Engine

abbrev ultra : Filter ℕ := (Ultrafilter.of atTop : Ultrafilter ℕ)

variable (e : Engine v Z J)

def limVal (x : v.Pose Z) (u : ∀ n, Orchestra p J n) : ℝ :=
  limUnder ultra (fun n => e.value (e.part x) (u n))

/-- PSH of limiting value, as needed for approximate arc test. -/
def ArcSound : Prop :=
  ∀ (X : Sheet p) (x u), e.Plays X x u → ∀ ε f,
    (∀ z, |f z - e.limVal (x z) (fun n => u n z)| ≤ ε) →
    X.AW ε f

variable {x : v.Pose Z} {u u' : ∀ n, Orchestra p J n}
  {b : ℝ} {c : Camp v Z}

lemma tendsto (h : ∀ᶠ n in atTop, e.Fits x (u n)) :
    Tendsto (fun n => e.value (e.part x) (u n)) ultra (nhds (e.limVal x u)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨_, _, hz⟩ := (isCompact_Icc (a := -e.bound) (b := e.bound)).ultrafilter_le_nhds
    ((Ultrafilter.of atTop).map fun n => e.value (e.part x) (u n))
    (le_principal_iff.mpr (Ultrafilter.of_le atTop (h.mono fun _ hn => abs_le.mp hn.bound)))
  exact ⟨_, hz⟩

def level (x : v.Pose Z) := e.limVal x (fun n => e.plain n x)
def target (c : Camp v Z) (d : c.D) := e.limVal (c.pose d) (fun n => e.canopy n c d)

lemma level_est (hx : x ∈ e.allowed) :
    |e.level x - e.scanVal x| ≤ e.δ * e.W.H :=
  le_of_tendsto (((e.tendsto ((e.plain_est hx).mono fun _ => And.left)).sub
    tendsto_const_nhds).abs) (Ultrafilter.of_le _ ((e.plain_est hx).mono fun _ => And.right))

variable {ξ w : Arrays S Z} {r : ℝ}

lemma lim_move (hb : b ∈ Icc 0 e.W.P)
    (h : ∀ᶠ n in atTop, e.Move x b ξ (u n) (u' n))
    (hc : |cost e.t.votes ξ - cost w ξ| ≤ r * b) :
    |e.limVal x u' + cost w ξ - e.limVal x u| ≤ (e.error + r) * b := by
  refine le_of_tendsto (((((e.tendsto (h.mono fun _ => Move.dst)).add tendsto_const_nhds).sub
    (e.tendsto (h.mono fun _ => Move.src)))).abs) (Ultrafilter.of_le _ ?_)
  filter_upwards [h] with n hn
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hc, abs_le.mp (hn.value_le hb)]

lemma target_est (hw : Tracks v e.t.votes w r)
    (hc : c.Good e.W.P e.W.N) {d : c.D} (hd : c.pose d ∈ e.allowed) :
    |e.target c d + cost w (c.volt d) - e.level (c.pose d)| ≤ (e.error + r) * e.W.P :=
  e.lim_move ⟨e.ok.P.1, le_rfl⟩ (e.canopy_move hc hd) (hw.volt e.ok.P.1 hc d)

lemma predict (hs : e.ArcSound) (hw : Tracks v e.t.votes w r)
    {q ε : ℝ} (herr : e.error + r ≤ q) (hq : 0 ≤ q) (hq' : 2 * (q * e.W.B) ≤ ε)
    (hd : 2 * e.δ ≤ ε) (rain : v.Pose Z → ℝ)
    (hr : ∀ x ∈ e.allowed, rain x = e.scanVal x) :
    Nonempty (Forecast v Z rain e.allowed w e.W.H e.W.P ε e.W.N) := by
  have h2q : 2 * q ≤ ε :=
    le_trans (by gcongr; exact le_mul_of_one_le_right hq e.ok.B) hq'
  have ht {c : Camp v Z} (hc : c.Good e.W.P e.W.N) {d} (ha : c.pose d ∈ e.allowed) :=
    abs_le.mp ((e.target_est hw hc ha).trans (mul_le_mul_of_nonneg_right herr e.ok.P.1))
  refine ⟨⟨e.target, ?_, ?_, ?_⟩⟩
  · intro c hc d ha
    rw [hr _ ha, abs_le]
    constructor <;> linarith only [ht hc ha, abs_le.mp (e.level_est ha),
      mul_le_mul_of_nonneg_left e.ok.P.2 hq,
      mul_le_mul_of_nonneg_right hq' e.ok.H.le, mul_le_mul_of_nonneg_right hd e.ok.H.le]
  · intro c c' hc hc' d d' ha eq
    have h := ht hc ha
    rw [eq] at ha h
    rw [abs_le]
    constructor <;> linarith only [h, ht hc' ha, mul_le_mul_of_nonneg_right h2q e.ok.P.1]
  · intro c hc X b hb f ξ ha hf
    obtain ⟨u, hu, hm⟩ := e.trace hc hb X ha hf
    refine hs _ _ _ hu _ _ (fun z => ?_)
    rw [sub_sub, add_comm, abs_sub_comm]
    exact (e.lim_move hb (hm z) (hw.trace hb.1 hc X ha z)).trans
      (mul_le_mul_of_nonneg_right (herr.trans (by linarith only [hq, h2q])) hb.1)

end Engine

class SoundAPI : Prop where
  sound {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {v : Venue l y}
      {Z : Finset ℕ} {ι : Type} [Fintype ι] {J : ι → LeafJob S.chassis}
      (e : Engine v Z J) : e.ArcSound

theorem tourAPI_of [RowAPI] [MeterAPI] [SoundAPI] : TourAPI := by
  constructor
  intro F _ _ S p l y Z N ε he B K K'
  let B' := max 1 B
  have hB : 1 ≤ B' := le_max_left _ _
  have bp := zero_lt_one.trans_le hB
  let q := ε / 2 / B'
  have hq : 0 < q := div_pos (by positivity) bp
  have hq' : 2 * (q * B') ≤ ε := by rw [div_mul_cancel₀ _ bp.ne']; linarith only
  let δ := q / (6 + |K'|)
  have hd : 0 < δ := div_pos hq (by positivity)
  have hd' : (6 + |K'|) * δ = q := mul_div_cancel₀ q (by positivity)
  obtain ⟨C, hC, θ, hθ⟩ := RowAPI.method l K N B' hB δ hd
  obtain ⟨η, hη, htr⟩ := MeterAPI.tracks l y Z δ hd
  refine ⟨C, hC, δ, hd, η, hη, θ, ?_⟩
  intro v ι _ J t allowed w hi hw hap hm H hH P hp α ha rain scanFn sweeps hr
  have hp' : P ∈ Icc 0 (B' * H) :=
    ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hH.le)⟩
  let e : Engine v Z J := {
    W := ⟨K, N, H, B', P, C, δ⟩
    α := α
    δ := δ
    t := t
    allowed := allowed
    ok := ⟨hB, hH, hp', hC, hd⟩
    alpha := ha
    delta := hd
    geom := hi
    method i r := Classical.choice (hθ H hH P hp' _ _ _ _ _ (hi.ordered i) (hi.norm_le i) (hm i))
    scanFn := scanFn
    sweeps := sweeps }
  refine e.predict (SoundAPI.sound e) (htr _ _ _ hw) ?_ hq.le hq' ?_ rain hr
  · change 5 * δ + Engine.aperture J * δ + δ ≤ q
    have hap' : Engine.aperture J ≤ |K'| := hap.trans (le_abs_self _)
    linarith only [hd', mul_le_mul_of_nonneg_right hap' hd.le]
  · change 2 * δ ≤ ε
    linarith only [hd', hd, mul_nonneg (abs_nonneg K') hd.le, hq', le_mul_of_one_le_right hq.le hB]

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
