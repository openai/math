module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Continuity
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.SurfaceEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.SurfaceGrowth
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Drive
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.PacketBounds

/-!
# Final assembly of Jet Sounding

*Arithmetic estimates* Lemma 11.3.

 In particular, the songbook splice certificate,
amplification and widths estimates here reuse work of CompositeHeights,
ModeEstimates and others. Seed bounds use Skip (in particular
`InputBounds.fast`, `earnings_pilot`, and compare also
`Pot.dist_eval`). Credits as in Jet files, project.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open CompositeHeights FourierGates VolumeComparison Puiseux
open OAI.NumberTheory.Transcendence.Schanuel Presentation Filter

private theorem sounding (rev : Reverbs) : Sounding where
  toReverbs := rev
  surface h norm hl q he ready _ _ hp _ hs hz L :=
    (h.surface norm hl q he ready hp hs hz).more
      (neg_nonpos.mp (Real.exp_le_one_iff.mp (hz.le.trans h.rw))) L
  splice q j hinj _ L v d := q.splice j hinj L v d
  basic := by
    intro _ V I a t J _ b l q hinj norm k η hk hη n K _ _ φ N budget r F ht hfree X g hg
    cases hg with | title j =>
    filter_upwards [hfree (ModeEstimates.tones_step hk hη n)] with i hi
    simp only [WindingLayout.LoopData.fleet, (r.split j).up, ht]
    let d := ModeEstimates.count k η n Nat.succ i
    have splice := q.splice j (hinj j) (pageLen Nat.succ n) i d
    rw [norm] at splice
    apply splice_imp splice
    intro Y _ _ M
    apply Nodes.mono
    · rw [div_le_iff₀' (VolumeComparison.tick_pos i)]
      refine le_trans ?_ hi.1
      unfold pulseLo
      exact (by ring : _ = _).le
    · rw [← Nat.cast_le (α := ℝ)]
      refine le_trans ?_ (Nat.le_ceil _)
      rw [le_div_iff₀' (VolumeComparison.tick_pos i)]
      unfold pulseHi
      push_cast
      rw [mul_assoc, mul_left_comm]
      gcongr 1
      refine le_trans hi.2.le ?_
      exact (by ring : _ = _).le

open Circuit CAT
attribute [local instance] ShiftedLattice.clipTail

/-! ### Varying seeds: fluidity -/

section
variable [OperatorBounds] {ι : Type} {G : Presentation.Reg ι → Type}
    {C : PriceSystem ι} {X : Presentation.Reg ι} {P : ∀ X, G X → Prop}

omit [OperatorBounds] in
private lemma fluid_apply {Y : Type*} [MetricSpace Y] {u : Ultrafilter ι}
    {x : (ι → Spin) → Y} (hx : Fluid u x)
    (f : (ι → Spin) → Y → Y)
    (h : ∀ y, Fluid u (f · y))
    (hi : ∀ t, Isometry (f t)) :
    Fluid u (fun t => f t (x t)) where
  continuous := (continuous_prod_of_continuous_lipschitzWith'
    (fun p => f (fun _ => p.1) p.2) 1 (fun a => (hi (fun _ => a)).lipschitzWith)
    (fun y => (h y).continuous)).comp (continuous_id.prodMk hx.continuous)
  agrees ht := (congrArg _ (hx.agrees ht)).trans ((h _).agrees ht)
private lemma seed_fluid {u : Ultrafilter ι} (σ : (ι → Spin) → Program C.mood G)
    (h : ∀ {Y} (s : Script G Y), s.All P → ∀ y : Hall C (Y.safe C.mood),
      Fluid u (fun t => (s.eval (σ t)).act C y))
    {x : Seed G X} (hx : x.All P) :
    Fluid u (fun t => x.eval C (σ t)) := by
  induction x with
  | O | flag | ghz => exact Still.fluid (fun _ _ => rfl) _
  | tensor _ _ hi hj =>
    have hi := hi hx.1
    have hj := hj hx.2
    simp only [Seed.eval]
    exact ⟨continuous_pack.comp (hi.continuous.prodMk hj.continuous),
      fun ht => congrArg₂ (· ⊠ ·) (hi.agrees ht) (hj.agrees ht)⟩
  | seg _ _ _ hi hj =>
    have hi := hi hx.1
    have hj := hj hx.2
    simp only [Seed.eval]
    exact ⟨continuous_chord hi.continuous hj.continuous continuous_const,
      fun ht => congrArg₂ (chord · · _) (hi.agrees ht) (hj.agrees ht)⟩
  | perm _ _ hi =>
    have hi := hi hx
    simp only [Seed.eval]
    exact ⟨(continuous_run _).comp hi.continuous, fun ht => congrArg _ (hi.agrees ht)⟩
  | gate s x hi =>
    exact fluid_apply (hi hx.2) (fun t => (s.eval (σ t)).act C)
      (h s hx.1) (fun _ => Mov.isometry_act _)

/-! ### Quantitative variant at offered seeds -/

private lemma seed_bound {σ τ : Program C.mood G}
    {d : EvaluationScale ι} {n : ℕ} (t : d.Trial C)
    {e : ℝ} (he : 0 ≤ e)
    (earn : ∀ Y g, P Y g → Earnings C σ (n * d.R) Y g)
    (pay : ∀ {Y} (s : Script G Y), s.All P → s.depth ≤ n → ∀ y,
      d.Fast (EvaluationScale.tariff n n) (hallO C _) y →
        dist ((s.eval σ).act C y) ((s.eval τ).act C y) ≤ e)
    {x : Seed G X} (hx : x.All P) (offer : d.InputBounds n x) :
    dist (x.eval C σ) (x.eval C τ) ≤ 2 ^ x.depth * e := by
  have mono : Monotone (fun m : ℕ => (2:ℝ)^m * e) :=
    fun _ _ h => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) he
  induction x with
  | O | flag | ghz =>
    simp only [Seed.eval, dist_self]
    positivity
  | tensor _ _ hi hj =>
    rw [Seed.eval, Seed.eval, Seed.depth, pow_succ, mul_two, add_mul]
    exact (dist_pack_le ..).trans (add_le_add
      ((hi hx.1 offer.of_tensor.1).trans (mono (le_max_left ..)))
      ((hj hx.2 offer.of_tensor.2).trans (mono (le_max_right ..))))
  | seg u _ _ hi hj =>
    rw [Seed.eval, Seed.eval, Seed.depth, pow_succ, mul_two, add_mul]
    refine (dist_chord_le ..).trans (add_le_add ?_ ?_)
    · exact (mul_le_of_le_one_left dist_nonneg
        (sub_le_self _ (unitInterval.nonneg _))).trans
        ((hi hx.1 offer.of_seg.1).trans (mono (le_max_left ..)))
    · exact (mul_le_of_le_one_left dist_nonneg (unitInterval.le_one _)).trans
        ((hj hx.2 offer.of_seg.2).trans (mono (le_max_right ..)))
  | perm _ _ hi =>
    rw [Seed.eval, Seed.eval, Seed.depth, dist_run]
    exact (hi hx offer.of_perm).trans (mono (Nat.le_succ _))
  | gate s x hi =>
    rw [Seed.eval, Seed.eval, Seed.depth, pow_succ, mul_two, add_mul]
    refine (dist_triangle _ ((s.eval τ).act C (x.eval C σ)) _).trans (add_le_add ?_ ?_)
    · refine (pay s hx.1 offer.of_gate.2 _ ?_).trans
        (le_mul_of_one_le_left he (one_le_pow₀ (by norm_num)))
      exact offer.of_gate.1.fast t (hx.2.imp earn)
    · rw [Mov.dist_act]
      exact (hi hx.2 offer.of_gate.1).trans (mono (le_max_right ..))

end

private theorem reverbs (r : Ripple) : Reverbs where
  toRipple := r
  reverb := by
    intro _ A I _ _ _ B m V a L σ S surf α β hα hβ N ε hε
    obtain ⟨C, -, rates⟩ := r.rated surf hα hβ
    let n := max N ⌈C⌉₊
    have hN : N ≤ n := le_max_left ..
    have hc : C ≤ n := (Nat.le_ceil C).trans (Nat.cast_le.mpr (le_max_right ..))
    let M := max n (EvaluationScale.tariff n n)
    have hn : n ≤ M := le_max_left ..
    have hsmall : 0 < ε / 2^N := by positivity
    have small : ε / 2^N ≤ ε :=
      div_le_self hε.le (one_le_pow₀ (by norm_num))
    obtain ⟨δ, hδ, wa⟩ := r.wave surf hα hβ M hsmall
    refine ⟨δ, hδ, ?_⟩
    intro K _ φ ℓ hd hS ι F R hR
    specialize rates φ ℓ hd hS F hR
    specialize wa φ ℓ hd hS F hR
    constructor
    · constructor
      · exact wa.fluid
      · intro X s hs depth x hx t u near
        have depth' := depth.trans (hN.trans hn)
        refine (wa.bound s hs depth' x ?_ t u near).trans
          (mul_le_mul_of_nonneg_right small hR.le)
        exact hx.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN.trans hn)) hR.le) le_rfl
    · intro X x hx
      exact seed_fluid _ wa.fluid hx
    · intro X x hx k l hk crew depth tepid hl flagTemplateLaws t u near
      let d : EvaluationScale ι := ⟨k, R, hk, hR, l, F.b.step, F.b.U⟩
      have t0 : d.Trial F.C := ⟨flagTemplateLaws, Nat.zero_lt_of_lt hl, rfl, le_rfl⟩
      have offer : d.InputBounds N x := ⟨crew, tepid, depth⟩
      refine (seed_bound t0 (mul_nonneg hsmall.le hR.le) ?_ ?_ hx (offer.mono hN)).trans ?_
      · intro Y g pg
        have earn := earnings_pilot F.C (fun i => ℓ.port _ (t i))
          ((rates Y g pg).mono fun _ hi => hi _)
        exact earn.mono (mul_le_mul_of_nonneg_right hc hR.le)
      · intro Y s hs depth' y fast
        exact wa.bound s hs (depth'.trans hn) y
          ((fast.mono (le_max_right ..)).symm.rapid) t u near
      · refine le_trans
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) depth)
            (mul_nonneg hsmall.le hR.le)) ?_
        rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]

public theorem Sounding.of_prerequisites (r : Ripple) : Sounding :=
  sounding (reverbs r)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
