module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.MeterBounds

/-!
# Meter: prices on reading and tiny
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology CuspComparison
open scoped Alphabet unitInterval

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped BigOperators

lemma tilt_same (F : ThermalInput) (n : ℕ) : tilt F n n = 1 :=
  div_self (F.unit_pos n).ne'

section
variable [Digit] {X Q : Type} [Alphabet X] [Alphabet Q] [Fintype X] [Fintype Q]

-- As in Scrip.expect.
private lemma avg_unif (f : X → ℝ) : (unif X).avg f = 𝔼 x, f x := by
  rw [unif_eq, Law.avg_uniform, Finset.expect_eq_sum_div_card, Finset.card_univ, smul_eq_mul]
  ring

lemma gauge_eq (p : X → Q → ℂ) : gauge p = √2 * rmsRe p := by
  rw [CuspComparison.gauge,rmsRe, ← avg_unif,unif_prod,Law.avg_prod,Real.sqrt_mul (by norm_num)]

variable (F : ThermalInput) [F.MatchedTemperature] [DecidableEq Q]

lemma ceiling_song (p : X → Q → ℂ) (n : ℕ) :
    Ceiling (choir F X Q n p) n (gauge p) := by
  simpa [tilt_same,gauge_eq] using ceiling_choir (F := F) (m := n) (n := n) p

omit [F.MatchedTemperature] in
lemma choir_eq (p : X → Q → ℂ) (n : ℕ) :
    choir F X Q n p = fun _ => bend (score F n fun _ => p) :=
  funext fun _ => song_eq F n (fun _ => p)

end

attribute [local instance low] Fintype.ofFinite
open Classical

section

variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [OldUnits]
  {X Q S T : Type} [Alphabet X] [Alphabet Q]

lemma chair_tap {l u} (h : l ≤ u) (f : X → S) (n : ℕ) :
    TapUp (black F n X) (chair F X l u f) l :=
  ((lit_scale F X).taps _ _ _ _ f _ _ h ((lit_scale F X).reads n f _ _ h)).2

variable [PreservesMeans] [F.MatchedTemperature]

lemma charge_read {l u} (h : l ≤ u) (f : X → S)
    (g : X → T) (p : X → Q → ℂ) (hp : Refines g p) :
    charge F u (reread F.A l u f) p ≤ CuspComparison.gauge p + 2*((u-l)*√((unif X).CE g f)) := by
  have c := ceiling_song F p 0
  rw [choir_eq] at c
  rw [charge_zero_stage,choir_eq]
  have d := (melt_price F 0 0 X).label _ _ _ _ ((scale F Q).snow 0 u) h _ _ _
    ((lit_scale F X).reads 0 f _ _ h) g _ (by
      intro _ _ _ _ _ k
      unfold score
      apply Finset.sum_congr rfl
      intro j _
      dsimp only
      rw [hp (congrFun k j)]) _ c
  rw [tilt_same, mul_one] at d
  exact d.le

lemma charge_hot {l u} (h : l ≤ u) (f : X → S) (p : X → Q → ℂ) (hp : Refines f p) :
    charge F u (reread F.A l u f) p ≤ CuspComparison.gauge p := by
  simpa [Law.Reads.refl.CE_eq_zero] using charge_read F h f f p hp

lemma charge_ghost (u) {l v} (h : l ≤ v) (f : X → S)
    (g : Q → T) (p : X → Q → ℂ) (hp : ∀ x, Refines g (p x)) :
    charge F u (reread F.A l v f) p ≤ CuspComparison.gauge p + 4*|u-l| * √(shannon g) := by
  have c := ceiling_song F p 0
  rw [choir_eq] at c
  rw [charge_zero_stage,choir_eq]
  have d := (melt_price F 0 0 Q).ghost _ _ _ (chair_tap F h f 0) _ _ _
    ((scale F Q).snow 0 u) g _ (by
      intro _ _ _ _ _ k
      unfold score
      apply Finset.sum_congr rfl
      intro j _
      dsimp only
      rw [hp _ (congrFun k j)]) _ c
  rw [tilt_same, mul_one, ← mul_assoc, ← mul_assoc] at d
  apply d.le.trans
  gcongr
  have : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  linarith only [this]

end

structure Coefficients (d r C : ℝ) : Prop where
  pos : 0 < r
  const : 1 ≤ C
  decay [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature]
    {X S Q : Type} [Alphabet X] [Alphabet Q] {l u a : ℝ}
    (h : l ≤ u) (hl : -d ≤ l) (hu : u ≤ d) (ha : 1 ≤ a)
    (f : X → S) {z : X → ℂ} {w : Q → ℂ} (s : EvenList w)
    (hw : ∀ q, ‖w q‖ ≤ d) (hz : ∀ x, ‖z x‖ ≤ Real.exp (-a * F.k)) :
    charge F u (reread F.A l u f) (tone z w) ≤ C * Real.exp (-r*a)

lemma coefficients [OldUnits] [PreservesMeans] (d : ℝ) : ∃ r C : ℝ, Coefficients d r C := by
  obtain ⟨r,C,p,m,b⟩ := paths.tiny d one_pos (le_max_right d 1)
  refine ⟨r,C,p,m,?_⟩
  intro _ _ F _ _ _ X S Q _ _ l u a h hl hu ha f z w s hw hz
  rw [charge_zero_stage]
  have c := b F 0 0 Q (abs_le.mpr ⟨hl,h.trans hu⟩) (abs_le.mpr ⟨hl.trans h,hu⟩) ha
    _ _ _ _ (fun _ => F.warm_page 0 X) (chair_tap F h f 0) ((scale F Q).snow 0 u)
    _ (fun _ _ q => le_max_of_le_left (hw q)) (fun _ _ => s)
    (fun t => z (t.2.2.1 t.2.2.2)) (fun _ => hz _)
  rw [tilt_same,mul_one] at c
  exact c.le

lemma charge_tame [OldUnits] [PreservesMeans]
    [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature]
    {l u : ℝ} (h : l ≤ u) (d : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {X S Q : Type} [Alphabet X] [Alphabet Q] (f : X → S)
      {z : X → ℂ} {w : Q → ℂ}, EvenList w →
    (∀ q, ‖w q‖ ≤ d) → (∀ x, ‖z x‖ ≤ δ) →
      charge F u (reread F.A l u f) (tone z w) ≤ ε := by
  obtain ⟨r,C,b⟩ := coefficients (max d (max (-l) u))
  have t : Tendsto (fun a => C * Real.exp (-r * a)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos b.pos))).const_mul C
  obtain ⟨a,ha,k⟩ := ((eventually_ge_atTop 1).and (t.eventually (ge_mem_nhds he))).exists
  refine ⟨Real.exp (-a * F.k),Real.exp_pos _,?_⟩
  intros _ _ _ _ _ f _ _ s hw hz
  exact (b.decay F h (neg_le.mpr (le_max_of_le_right (le_max_left ..)))
    (le_max_of_le_right (le_max_right ..)) ha f s (fun q => le_max_of_le_left (hw q)) hz).trans k

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
