module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Mouth
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.ContactDefs
public import OAI.NumberTheory.Langlands.Jordan
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Contact
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedRoom
import OAI.NumberTheory.Langlands.Jordan.Subdivision
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Metrizable.Urysohn

/-!
Removing rational and mask restrictions on the clip upper bound.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hint

section
/-
Only literal links are needed when extending a reel estimate
beyond rational speeds: a slightly slower test takes a superset.
-/

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}
  {w w' : S.clock.Panel → ℝ}

variable {r : Station I l y} {A : Badges} {U : UFrame I}
  {v : Viewport U} {D : Set (U.Sky (r.poses A))} {x z : ℕ}
  {Ω : Set (Offset S.n F)} {t : ℝ}

lemma slow_inlet (h : w ≤ w') (ht : 0 ≤ t) :
    r.inlet A v D x z w' t Ω ⊆ r.inlet A v D x z w t Ω := by
  refine Set.inter_subset_inter .rfl (U.sees_mono ?_)
  rintro ⟨i, P⟩ ⟨a, b, g, hg, l, e, c⟩
  exact ⟨a, b, g, hg, l, e, FieldSetup.Scope.Quake.Contact.slower c
    (mul_nonneg (v.width_pos i).le ht) h⟩

end

section
/-
Extending mask upper bounds through null masks.

Treat the literal empty set separately (if the measure has atoms,
a small positive mask need not exist). Around a point of any nonempty
null mask we can make a tiny positive mask and take the union.
-/

open _root_.MeasureTheory Set Filter _root_.Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [LocallyCompactSpace X] [T2Space X]
  {μ : Measure X} [Measure.Regular μ] [SFinite μ] [Measure.IsOpenPosMeasure μ]

private lemma thicken {Ω : Jordan μ} (hne : Ω ≠ ⊥)
    {r : ℝ} (hr : μ.real Ω < r) :
    ∃ Δ : Jordan μ, Ω ≤ Δ ∧ 0 < μ.real Δ ∧ μ.real Δ < r := by
  obtain ⟨U, sub, o, h⟩ := exists_isOpen_lt_of_lt (Ω : Set X) (ENNReal.ofReal r)
    ((ENNReal.lt_ofReal_iff_toReal_lt Ω.finite).mpr hr)
  obtain ⟨x, hx⟩ := Jordan.nonempty.mpr hne
  obtain ⟨V, v, hv, g⟩ := Jordan.exists_open μ (o.mem_nhds (sub hx))
  let Δ := Ω ⊔ V
  have vu : (V : Set X) ⊆ U := subset_closure.trans g
  refine ⟨Δ, le_sup_left, ?_, ?_⟩
  · have le : (V : Set X) ⊆ Δ := (show V ≤ Δ from le_sup_right)
    exact ENNReal.toReal_pos ((v.measure_pos μ ⟨x, hv⟩).trans_le (measure_mono le)).ne'
      Δ.finite
  · have le : (Δ : Set X) ⊆ U := union_subset sub vu
    exact (ENNReal.lt_ofReal_iff_toReal_lt Δ.finite).mp ((measure_mono le).trans_lt h)

theorem via_thickening {Ω : Jordan μ} (hne : Ω ≠ ⊥)
    (g : ℝ → ℝ) (cg : ContinuousAt g (μ.real Ω))
    {r : ℝ} (h : ∀ Δ : Jordan μ, Ω ≤ Δ → 0 < μ.real Δ → r ≤ g (μ.real Δ)) :
    r ≤ g (μ.real Ω) := by
  by_contra! lt
  obtain ⟨a, b, ab, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (cg.preimage_mem_nhds (gt_mem_nhds lt))
  obtain ⟨Δ, le, pos, small⟩ := thicken hne ab.2
  have bad : g (μ.real Δ) < r :=
    sub ⟨ab.1.trans_le (measureReal_mono le Δ.finite), small⟩
  exact bad.not_ge (h Δ le pos)

end

section
/-
Removing the rational and positive mask restrictions from clip upper bounds.
-/

open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}
  {r : Station I l y} {A : Badges} {U : UFrame I}
  {v : Viewport U} {D : Set (U.Sky (r.poses A))} {x z : ℕ}
  [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]
  {c : Capsule C (r.poses A)} {hc : c.Valid U}

local notation "μ" => Offset.Haar S.n F S.b

public theorem unveil {w : S.clock.Panel → ℝ}
    (hw : ∀ i, 0 < w i) {Ω : Jordan μ}
    {t : ℝ} (ht : 0 < t) (j : ℝ) (σ : ℝ) (H : S.clock.Panel → ℝ)
    (has : c.HasReel hc v D x z w t Ω (j*t))
    (view : ∀ Δ : Jordan μ, 0 < (μ).real Δ →
      ∀ᶠ w' in 𝓝 w, (∀ i, ∃ q : ℚ, w' i = (q : ℝ)) →
        c.HasReel hc v D x z w' t Δ (j*t) ∧
        TailLE (c.reel hc v D x z w' t Δ (j*t)) ⊥
          (σ * (μ).real Δ * S.clock.contact w' H j)) :
    TailLE (c.reel hc v D x z w t Ω (j*t)) ⊥
      (σ * (μ).real Ω * S.clock.contact w H j) := by
  intro a ha
  by_cases ne : Ω = ⊥
  · subst Ω
    have e : c.reel hc v D x z w t (⊥ : Jordan μ) (j*t) = ⊥ := by
      unfold Capsule.reel
      apply Surface.env_free
      simp
    rw [e]
    simp
  have : MeasureTheory.Measure.Regular μ :=
    MeasureTheory.Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  refine via_thickening ne (fun m => a * (σ * m * S.clock.contact w H j))
    (by fun_prop) ?_
  intro Δ sub pos
  obtain ⟨f, hf, lt, rat⟩ := rat_ascenders w
  have lim : Tendsto (fun n => a * (σ * (μ).real Δ * S.clock.contact (f n) H j))
      atTop (𝓝 (a * (σ * (μ).real Δ * S.clock.contact w H j))) :=
    (S.clock.tendsto_contact hf (tendsto_const_nhds (x := H)) (tendsto_const_nhds (x := j))
      (fun i => (hw i).ne')).const_mul _ |>.const_mul _
  apply ge_of_tendsto lim
  filter_upwards [hf.eventually (view Δ pos)] with n hn
  obtain ⟨has', bd⟩ := hn fun i => (rat n i).imp fun _ eq => eq.symm
  have slow : f n ≤ w := fun i => (lt n i).le
  exact (clip_mono_left (has.forms.le (has'.forms.covers.subdomain
    ((slow_inlet slow ht.le).trans (Station.inlet_mono .rfl sub)))) _ _).trans (bd a ha)

end

end OAI.NumberTheory.Langlands.LatticeModifications.Hint
end

/-!
Clip bounds at every aperture pay an integral upper bound for the reel.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hint

open Set intervalIntegral

private lemma secant {r f : ℝ → ℝ} (cf : Continuous f) {j : ℝ} (hj : 0 < j)
    (h : ∀ a b, 0 ≤ a → a < b → b ≤ j → r b - r a ≤ (b-a)*f b) :
    r j - r 0 ≤ ∫ t in (0:ℝ)..j, f t := by
  apply le_of_forall_pos_le_add
  intro ε he
  set e := ε/j
  obtain ⟨δ, d, osc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := 0) (b := j)).uniformContinuousOn_of_continuous cf.continuousOn)
    e (div_pos he hj)
  have small (a b : ℝ) (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ j)
      (sh : b-a < δ) :
      r b - r a ≤ ∫ t in a..b, f t + e := by
    apply (h a b ha ab hb).trans
    rw [← smul_eq_mul, ← integral_const]
    apply integral_mono_on ab.le intervalIntegrable_const
      ((cf.add continuous_const).intervalIntegrable ..)
    rintro t ⟨at', tb⟩
    have k := osc b ⟨ha.trans ab.le, hb⟩ t ⟨ha.trans at', tb.trans hb⟩
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr tb)]; linarith)
    rw [Real.dist_eq, abs_lt] at k
    change _ ≤ f t + e
    linarith

  have ci : Continuous (fun t => f t + e) := cf.add (continuous_const (y := e))
  have chain (n : ℕ) {b : ℝ} (pos : 0 < b) (le : b ≤ j) (bd : b ≤ n*(δ/2)) :
      r b - r 0 ≤ ∫ t in (0:ℝ)..b, f t + e := by
    induction n generalizing b with
    | zero =>
      simp only [Nat.cast_zero, zero_mul] at bd
      exact (pos.not_ge bd).elim
    | succ n ih =>
      by_cases fast : b < δ
      · exact small _ _ le_rfl pos le (by simpa)
      let a := b-δ/2
      have ap : 0 < a := by dsimp [a]; linarith
      have ab : a < b := sub_lt_self _ (by positivity)
      push_cast at bd
      rw [← sub_add_sub_cancel _ (r a),
        ← integral_add_adjacent_intervals (ci.intervalIntegrable 0 a) (ci.intervalIntegrable a b),
        add_comm]
      exact add_le_add (ih ap (ab.le.trans le) (by dsimp [a]; linarith))
        (small _ _ ap.le ab le (by dsimp [a]; linarith))
  obtain ⟨n, nj⟩ := exists_nat_gt (j/(δ/2))
  apply (chain n hj le_rfl ((div_lt_iff₀ (by positivity)).mp nj).le).trans
  rw [integral_add (cf.intervalIntegrable ..) intervalIntegrable_const, integral_const,
    sub_zero, smul_eq_mul, mul_div_cancel₀ ε hj.ne']

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}
  {r : Station I l y} {A : Badges} {U : UFrame I}
  {v : Viewport U} {D : Set (U.Sky (r.poses A))} {x z : ℕ}
  {Ω : Set (Offset S.n F)} {t : ℝ}
  {w : S.clock.Panel → ℝ}
  [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]
  {c : Capsule C (r.poses A)} {hc : c.Valid U}

lemma fill (ht : 0 < t) {j : ℝ} (hj : 0 < j) {f : ℝ → ℝ} (cf : Continuous f)
    (has : c.HasReel hc v D x z w t Ω (j*t))
    (h : ∀ b, 0 < b → b ≤ j → TailLE (c.reel hc v D x z w t Ω (b*t)) ⊥ (f b)) :
    rk (c.reel hc v D x z w t Ω (j*t)) ≤ t * ∫ b in (0:ℝ)..j, f b := by
  let g b := rk (c.reel hc v D x z w t Ω (b*t))
  have e : g 0 = 0 := by
    dsimp only [g, Capsule.reel]
    rw [zero_mul, Surface.env_free _ (fun _ _ => le_rfl), Snapshot.rk_bot]

  rw [← integral_const_mul]
  change g j ≤ _
  rw [show g j = g j - g 0 by rw [e, sub_zero]]
  refine secant (by fun_prop) hj ?_
  intro a b ha ab bj
  have has' := has.down (mul_le_mul_of_nonneg_right bj ht.le)
  have nn := mul_pos (sub_pos.mpr ab) ht
  have k := h b (ha.trans_lt ab) bj _ nn
  rw [clip, has'.lower_reel nn.le, show b*t - (b-a)*t = a*t by ring,
    mul_assoc] at k
  simpa only [gap, inf_bot_eq, Snapshot.rk_bot, sub_zero] using k

end OAI.NumberTheory.Langlands.LatticeModifications.Hint
