module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.VisibilityBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.FrameRotation
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SmallError

/-! # Activation bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open StateSpace

variable [CoreFacts] [AmbientSpace.AmbientFacts]

variable {ι : Type} [Fintype ι]

lemma dist_step {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
    (x : StateSpace A t ι) (B : DigitBand ι) :
    dist (x.restrict B) (B.step A t 0) ≤ dist x.val (AmbientSpace.step A t ι 0) := by
  rw [← AmbientSpace.restrict_step]
  exact AmbientSpace.dist_restrict _ (lives x) (AmbientSpace.step_lives _)

omit [AmbientSpace.AmbientFacts] [CoreFacts] in
lemma Ticket.ordinary {A : Arena} {t : Therm} {B : DigitBand ι} {x : A (Labels B)} {k C}
    (h : Ticket t k x C) :
    dist x (B.step A t 0) ≤ t.width * √(Real.log k) + √C := by
  rw [← Real.sqrt_sq t.width_nonneg, ← Real.sqrt_mul (sq_nonneg _)]
  apply le_of_sq_le_sq _ (by positivity)
  apply h.sq.trans
  generalize t.width ^ 2 * Real.log k = a
  have sq (b : ℝ) : b ≤ √b ^ 2 := (Real.sqrt_le_iff.mp le_rfl).2
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg C,
    sq a, sq C]

variable [DecidableEq ι]

lemma stepShift [ActionFacts] [StepMotion] (t : Therm) (R : ℝ) :
    ∃ D, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] (x : StateSpace A t ι) {h : Matrix ι ι ℝ},
      |h.det| = 1 → frost h ≤ R^2 →
      dist (x.act h).val (AmbientSpace.step A t ι 0) ≤ dist x.val (AmbientSpace.step A t ι 0) + D := by
  obtain ⟨C,-,shift⟩ := StepMotion.step_code R
  refine ⟨C * t.width * √(Nat.card ι), ?_⟩
  intro A _ _ x h det bound
  have bnd : L2Bound R h := by
    intro v
    calc
      _ ≤ frost h * ∑ i, (v i)^2 := by
        rw [frost, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        simpa [Matrix.mulVec, dotProduct, massSq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (h i) v
      _ ≤ _ := mul_le_mul_of_nonneg_right bound (by positivity)
  have batch := batch_code det
  apply le_of_tendsto ((implement det batch x).dist tendsto_const_nhds)
  filter_upwards [shift det bnd batch] with n hn
  calc
    _ = dist (run (code h n) (x.rho n)) ((radial n).step A t 0) := by
      have e : AmbientSpace.step A t ι 0 = AmbientSpace.embed t ((radial n).step A t 0) :=
        AmbientSpace.steps_embed (fun _ => 0)
          (fun _ => neg_nonpos.mpr (Int.natCast_nonneg _))
          (fun _ => Int.natCast_nonneg _)
      rw [e, (AmbientSpace.isometry_embed _).dist_eq]
    _ ≤ _ := by
      refine (dist_triangle _ (run (code h n) _) _).trans (add_le_add ?_ (hn t).1)
      rw [dist_run]
      exact dist_step ..

section
variable {α : Type} {l : Filter α} {k : α → ℝ}
variable {A : α → Arena} [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold]
variable {m : ∀ i, Meter (A i)} {t : Therm} {q : Query ι} {v : ∀ i, DepthState (A i) ι (k i)}
variable {r : Lights ι} {toll : ℝ → ℝ}
local notation "a" => fun i => bulb t r (v i)

omit [DecidableEq ι] [CoreFacts] in
lemma burn_uniform [MaxwellConstruction] [WarmFacts]
    (t : Therm) (hr : NaturalPrefixActions r) (d : ℝ) :
    ∃ D : ℝ,
    ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {k : ℝ} {x : DepthState A ι k},
      Heats t x → Ticket t k x d →
      (bulb t r x).length ≤ t.width * Real.log k + D ∧
      dist (bulb t r x).val (AmbientSpace.step A t ι 0) ≤ t.width * √(Real.log k) + D := by
  obtain ⟨_,C,B⟩ := prefixProject_bounds (ι := ι) t.width
  refine ⟨max d (√d + C), ?_⟩
  intro A _ _ k x h ticket
  have p : bulb t r x ∈ participants t r x := .inl rfl
  have g := B le_rfl hr h _ p
  have lo : (dark ι k).lo ≤ 0 := fun _ => neg_nonpos.mpr (Int.natCast_nonneg _)
  have hi : 0 ≤ (dark ι k).hi := le_rfl
  constructor
  · rw [participants_length hr h p]
    refine (length_warm h).trans ?_
    rw [AmbientSpace.length_embed lo hi]
    exact ticket.length.trans (add_le_add le_rfl (le_max_left ..))
  · apply g.dist_le.trans
    have e : AmbientSpace.step A t ι 0 = AmbientSpace.embed t ((dark ι k).step A t 0) :=
      AmbientSpace.steps_embed _ lo hi
    rw [e, (AmbientSpace.isometry_embed _).dist_eq]
    apply le_trans _ (add_le_add le_rfl (le_max_right ..))
    rw [← add_assoc]
    exact add_le_add ticket.ordinary le_rfl

omit [DecidableEq ι] [CoreFacts] in
lemma burn [MaxwellConstruction] [WarmFacts]
    (s : ControlledSeed l k m t q v) (hr : NaturalPrefixActions r) :
    (∃ b, ∀ i, (a i).Close b (depth (k i) + (1 : ℝ)) ∧ (a i).Tails b .high 0) ∧
    (∃ D : ℝ, ∀ᶠ i in l,
      (a i).length ≤ t.width * Real.log (k i) + D ∧
      dist (a i).val (AmbientSpace.step (A i) t ι 0) ≤ t.width * √(Real.log (k i)) + D) := by
  obtain ⟨b,C,B⟩ := prefixProject_bounds (ι := ι) t.width
  have p (i) : (a i) ∈ participants t r (v i) := .inl rfl
  have g (i) := B le_rfl hr (s.heats i) _ (p i)
  refine ⟨⟨b, fun i => ⟨(g i).close, (g i).high⟩⟩, ?_⟩
  obtain ⟨d,h⟩ := s.bounded
  obtain ⟨D,f⟩ := burn_uniform t hr d
  exact ⟨_, h.mono fun i seed => f (s.heats i) seed.ticket⟩

omit [AmbientSpace.AmbientFacts] [CoreFacts] [∀ i, (A i).FlagInterpolation] in
lemma Season.quiet (h : Season l k m)
    {X : α → Type} {u : ℝ} {x : ∀ i, A i (X i)} {z : ∀ i, X i → ℂ}
    (q : ∀ d : ℝ, ∃ C, ∀ᶠ i in l, (m i).Quiet u (x i) (z i) d C) :
    Pass l k id m u x z := by
  rintro Q _ w sym ⟨d,bd⟩
  obtain ⟨C,hc⟩ := q d
  apply faint_of_bound (faint_const h.grows C)
  filter_upwards [h.laws, hc] with i hi quiet
  obtain ⟨_,L⟩ := hi
  exact ⟨L.nonneg .., quiet _ _ (sym i) (bd i)⟩

omit [AmbientSpace.AmbientFacts] [CoreFacts] [∀ i, (A i).FlagInterpolation] in
lemma Season.pull {β : Type} {l' : Filter β} (h : Season l k m)
    {f : β → α} (hf : Tendsto f l' l) :
    Season l' (fun j => k (f j)) (fun j => m (f j)) where
  grows := h.grows.comp hf
  laws := hf.eventually h.laws

omit [Digit] [AmbientSpace.AmbientFacts] [CoreFacts] in
lemma outer : Tendsto Prod.fst (full l) l :=
  fun _ hs => show ∀ᶠ _ in l, ∀ᶠ _ : ℕ in atTop, _ from
    Filter.mem_of_superset hs (fun _ hi => Eventually.of_forall (fun _ => hi))

omit [AmbientSpace.AmbientFacts] [CoreFacts] [∀ i, (A i).FlagInterpolation] in
lemma AsymptoticMeasurements.season (h : AsymptoticMeasurements l k m) : Season l k m where
  grows := h.grows
  laws := by
    obtain ⟨_,g⟩ := h.laws
    exact .of_forall (fun i => ⟨_,g i⟩)

omit [Digit] [AmbientSpace.AmbientFacts] [CoreFacts] in
lemma compactSize (q : Query ι)
    {S : Set (Matrix ι ι ℝ)} (cp : IsCompact S) (det : ∀ h ∈ S, |h.det| = 1) :
    ∃ R : ℝ, 1 ≤ R ∧ ‖q‖ ≤ R ∧ (∀ h ∈ S, frost h ≤ R ^ 2) ∧
      (∀ h ∈ S, ‖frame q h‖ ≤ R) := by
  have cont : ContinuousOn (fun h => max (frost h) ‖frame q h‖) S := by
    apply frost_continuous.continuousOn.sup
    apply ContinuousOn.norm
    intro h hh
    exact (continuousAt_frame q (abs_pos.mp (by rw [det h hh]; exact zero_lt_one))).continuousWithinAt
  obtain ⟨d,hd⟩ := cp.bddAbove_image cont
  let R := max (max 1 ‖q‖) d
  have r : 1 ≤ R := (le_max_left ..).trans (le_max_left ..)
  have b (h) (hh : h ∈ S) : frost h ≤ R ∧ ‖frame q h‖ ≤ R :=
    max_le_iff.mp ((hd ⟨h,hh,rfl⟩).trans (le_max_right ..))
  exact ⟨R,r,(le_max_right ..).trans (le_max_left ..),
    fun h hh => (b h hh).1.trans (by nlinarith), fun h hh => (b h hh).2⟩

lemma uniform_glow [MaxwellConstruction] [WarmFacts] [ActionFacts] [StepMotion] [FeeFacts]
    (lens : Lens r q) :
    Uniform q r := by
  intro t toll C S cp det
  obtain ⟨R,hr,qR,mass,size⟩ := compactSize q cp det
  obtain ⟨D,f⟩ := burn_uniform t lens.natural C
  obtain ⟨E,g⟩ := stepShift (ι := ι) t R
  refine ⟨max D (D+E), fun d => award ι t toll C (max d 1) R + 1, ?_⟩
  intro A _ _ m k L v seed x
  obtain ⟨l,w⟩ := f seed.heats seed.ticket
  refine ⟨by grind, fun h hh => ?_, fun d => ?_⟩
  · apply (g x (det h hh) (mass h hh)).trans
    linarith [le_max_right D (D+E)]
  · exact (L.rotate lens seed hr qR (show 0 < max d 1 by positivity)
      cp det mass size).mono fun _ h g hg => (h g hg).mono (le_max_left ..) le_rfl

lemma wide [MaxwellConstruction] [WarmFacts] [ActionFacts] [StepMotion] [FeeFacts]
    (s : ControlledSeed l k m t q v) (h : AsymptoticMeasurements l k m) (lens : Lens r q)
    {S : Set (Matrix ι ι ℝ)} (cp : IsCompact S) (det : ∀ g ∈ S, |g.det| = 1) :
    Wide l k m q a S := by
  obtain ⟨toll,L⟩ := h.laws
  obtain ⟨C,b⟩ := s.bounded
  obtain ⟨_, _, f⟩ := uniform_glow lens t toll C S cp det
  have quiet (d : ℝ) : ∃ C, ∀ᶠ i in l, ∀ᶠ n in atTop, ∀ g ∈ S,
      (m i).Quiet t.u (((a i).act g).rho n) (ask (frame q g)) d C := by
    exact ⟨_, b.mono fun i bi => (f (L i) bi).2.2 d⟩
  refine ⟨?_, quiet, ?_⟩
  · exact ⟨_, b.mono fun i bi => (f (L i) bi).2.1⟩
  · intro g gs
    apply (h.season.pull outer).quiet
    intro d
    obtain ⟨C,b⟩ := quiet d
    refine ⟨C, ?_⟩
    rw [eventually_curry_iff] at gs ⊢
    filter_upwards [gs, b] with i gi bi
    filter_upwards [gi, bi] with n gn bn
    exact bn _ gn

end
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
