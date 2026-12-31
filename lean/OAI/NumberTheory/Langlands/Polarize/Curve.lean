module

public import OAI.NumberTheory.Langlands.Polarize.Threshold
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith

/-!
# Polarizing prefix curves via maximizers

Paper 2, sensor recognition and price. For a concave prefix
length function, consider its peaks relative to each slope (maximizers
after subtracting that slope). If the slopes transform by a polarization
update, so do peaks! We specify the transformation by requiring at each
abscissa that some pair of supergradients are so related. This closed
condition is suited to passage to limits; no differentiability needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Polarize

open Set Filter Topology

local notation "I" => Icc (0 : ℝ) 1

structure Peak (p : ℝ → ℝ) (s t : ℝ) : Prop where
  mem : t ∈ I
  maximum {x : ℝ} : x ∈ I → p x - s * x ≤ p t - s * t

def HasSlopes (p : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∃ s ∈ I, Peak p s x

def Step (p q : ℝ → ℝ) (b : Bool) : Prop :=
  ∀ x ∈ I, ∃ s ∈ I, Peak p s x ∧ Peak q (updates [b] s) x

structure IsCurve (p : List Bool → ℝ → ℝ) : Prop where
  zero w : p w 0 = 0
  step w b : Step (p w) (p (b :: w)) b

def error (p : ℝ → ℝ) (x : ℝ) := x + p 1 - 2 * p x

def last (p : ℝ → ℝ) (s : ℝ) := sSup {t | Peak p s t}

section

variable {p q : ℝ → ℝ} {x y s t : ℝ} {b : Bool}

theorem Peak.anti (hx : Peak p s x) (hy : Peak p t y) (h : x < y) : t ≤ s := by
  apply le_of_mul_le_mul_right _ (sub_pos.2 h)
  linarith only [hx.maximum hy.mem, hy.maximum hx.mem]

theorem Peak.anti' (hx : Peak p s x) (hy : Peak p t y) (h : s < t) : y ≤ x :=
  le_of_not_gt fun he => h.not_ge (hx.anti hy he)

theorem Peak.right (hx : Peak p s x) (hy : y ∈ I) (h : x ≤ y) (h' : s ≤ t) :
    p y - t * y ≤ p x - t * x := by
  linarith only [hx.maximum hy, mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h)]

theorem Peak.left (hx : Peak p s x) (hy : y ∈ I) (h : y ≤ x) (h' : t ≤ s) :
    p y - t * y ≤ p x - t * x := by
  linarith only [hx.maximum hy, mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h)]

theorem HasSlopes.mono (h : HasSlopes p) : MonotoneOn p I := by
  intro x hx y hy le
  obtain ⟨s, hs, hpk⟩ := h y hy
  simpa using hpk.left hx le hs.1

theorem HasSlopes.bound (h : HasSlopes p) (hx : x ∈ I) (hy : y ∈ I) (le : x ≤ y) :
    p y - p x ≤ y - x := by
  obtain ⟨s, hs, hpk⟩ := h x hx
  linarith only [hpk.right hy le hs.2]

theorem HasSlopes.cont (h : HasSlopes p) : ContinuousOn p I := by
  have bound {x y} (hx : x ∈ I) (hy : y ∈ I) (le : x ≤ y) : dist (p y) (p x) ≤ dist y x := by
    simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 le),
      abs_of_nonneg (sub_nonneg.2 (h.mono hx hy le))] using h.bound hx hy le
  intro x hx
  refine Metric.continuousWithinAt_iff.2 fun ε hε => ⟨ε, hε, fun {y} hy hxy => ?_⟩
  rcases le_total x y with le | le
  · exact (bound hx hy le).trans_lt hxy
  rw [dist_comm]
  rw [dist_comm] at hxy
  exact (bound hy hx le).trans_lt hxy

theorem Step.before (h : Step p q b) : HasSlopes p := by
  intro x hx
  obtain ⟨s, hs, hp, -⟩ := h x hx
  exact ⟨s, hs, hp⟩

theorem Step.after (h : Step p q b) : HasSlopes q := by
  intro x hx
  obtain ⟨s, hs, -, hp⟩ := h x hx
  exact ⟨_, updates_mem _ hs, hp⟩

private theorem closed_peak (hc : ContinuousOn q I) (s v : ℝ) :
    IsClosed {z | z ∈ I ∧ v ≤ q z - s * z} :=
  isClosed_Icc.isClosed_le continuousOn_const
    (hc.sub (continuousOn_const.mul continuousOn_id))

theorem Step.peak (h : Step p q b) (hs : s ∈ I) (hx : Peak p s x) :
    Peak q (updates [b] s) x := by
  refine ⟨hx.mem, fun {y} hy => ?_⟩
  have hc := closed_peak h.after.cont (updates [b] s) (q y - updates [b] s * y)
  rcases lt_trichotomy y x with e | rfl | e
  · have hm : x ∈ closure (Ioo y x) := by rw [closure_Ioo e.ne]; exact ⟨e.le, le_rfl⟩
    refine (closure_minimal ?_ hc hm).2
    intro z hz
    have hm : z ∈ I := ⟨hy.1.trans hz.1.le, hz.2.le.trans hx.mem.2⟩
    obtain ⟨t, ht, hp, hq⟩ := h z hm
    exact ⟨hm, hq.left hy hz.1.le (updates_mono _ hs ht (hp.anti hx hz.2))⟩
  · exact le_rfl
  · have hm : x ∈ closure (Ioo x y) := by rw [closure_Ioo e.ne]; exact ⟨le_rfl, e.le⟩
    refine (closure_minimal ?_ hc hm).2
    intro z hz
    have hm : z ∈ I := ⟨hx.mem.1.trans hz.1.le, hz.2.le.trans hy.2⟩
    obtain ⟨t, ht, hp, hq⟩ := h z hm
    exact ⟨hm, hq.right hy hz.2.le (updates_mono _ ht hs (hx.anti hp hz.1))⟩

private theorem last_greatest (h : HasSlopes p) (s : ℝ) :
    IsGreatest {x | Peak p s x} (last p s) := by
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (h.cont.sub (continuousOn_const (c := s) |>.mul continuousOn_id))
  refine IsCompact.isGreatest_sSup ?_ ⟨z, hz, fun hy => hmax hy⟩
  have he : {x | Peak p s x} = {x | x ∈ I ∧ p z - s * z ≤ p x - s * x} := by
    ext x
    exact ⟨fun hx => ⟨(show Peak p s x from hx).mem, Peak.maximum hx hz⟩,
      fun hx => ⟨hx.1, fun hy => (hmax hy).trans hx.2⟩⟩
  rw [he]
  exact isCompact_Icc.of_isClosed_subset (closed_peak h.cont _ _) fun _ hx => hx.1

theorem HasSlopes.peak (h : HasSlopes p) (s : ℝ) : Peak p s (last p s) :=
  (last_greatest h s).1

theorem HasSlopes.anti (h : HasSlopes p) : Antitone (last p) := by
  intro s t hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  · exact (h.peak s).anti' (h.peak t) hst

end

private theorem mem₀ : (0 : ℝ) ∈ I := left_mem_Icc.2 zero_le_one
private theorem mem₁ : (1 : ℝ) ∈ I := right_mem_Icc.2 zero_le_one

/-- Upper semicontinuity of greatest maximizer from pointwise continuity. -/
theorem last_usc {X : Type*} [TopologicalSpace X] {p : X → ℝ → ℝ}
    (hs : ∀ z, HasSlopes (p z)) (hc : ∀ x ∈ I, Continuous (fun z => p z x)) (a : ℝ) :
    UpperSemicontinuous (fun z => last (p z) a) := by
  intro z y hy
  let x := last (p z) a
  have peak : Peak (p z) a x := (hs z).peak a
  rcases lt_or_ge 1 y with hi | hi
  · exact Eventually.of_forall fun w => ((hs w).peak a).mem.2.trans_lt hi
  have hmy : y ∈ I := ⟨peak.mem.1.trans hy.le, hi⟩
  have gap : p z y - a * y < p z x - a * x :=
    lt_of_not_ge fun he =>
      hy.not_ge ((last_greatest (hs z) a).2 ⟨hmy, fun hm => (peak.maximum hm).trans he⟩)
  filter_upwards [((hc y hmy).continuousAt.sub continuousAt_const).eventually_lt
    ((hc x peak.mem).continuousAt.sub continuousAt_const) gap] with w hw
  rcases lt_trichotomy (last (p w) a) y with h | h | h
  · exact h
  · exact False.elim (hw.not_ge (by rw [← h]; exact ((hs w).peak a).maximum peak.mem))
  · obtain ⟨b, -, hpk⟩ := hs w y hmy
    exact False.elim (hw.not_ge (hpk.left peak.mem hy.le (hpk.anti ((hs w).peak a) h)))

namespace IsCurve

variable {p : List Bool → ℝ → ℝ} {s x : ℝ}

theorem slopes (h : IsCurve p) (w) : HasSlopes (p w) :=
  (h.step w true).before

theorem range (h : IsCurve p) (w) (hx : x ∈ I) : p w x ∈ I := by
  constructor
  · rw [← h.zero w]
    exact (h.slopes w).mono mem₀ hx hx.1
  · have hb := (h.slopes w).bound mem₀ hx hx.1
    rw [h.zero w, sub_zero, sub_zero] at hb
    exact hb.trans hx.2

theorem peak (h : IsCurve p) (hs : s ∈ I) (hx : Peak (p []) s x) (w) :
    Peak (p w) (updates w s) x := by
  induction w with
  | nil => simpa only [updates]
  | cons b w ih =>
    have he : updates (b :: w) s = updates [b] (updates w s) := by cases b <;> simp [updates]
    rw [he]
    exact (h.step w b).peak (updates_mem _ hs) ih

theorem le_if_zero (h : IsCurve p) (hs : s ∈ I) (hx : Peak (p []) s 0) (w) :
    p w 1 ≤ updates w s := by
  simpa [h.zero] using (h.peak hs hx w).maximum mem₁

theorem ge_if_one (h : IsCurve p) (hs : s ∈ I) (hx : Peak (p []) s 1) (w) :
    updates w s ≤ p w 1 := by
  simpa [h.zero] using (h.peak hs hx w).maximum mem₀

theorem error_le (h : IsCurve p) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (has : a ≤ s) (hsb : s ≤ b) (w) :
    error (p w) (last (p []) s) ≤
      1 - updates w b + updates w a + (last (p []) a - last (p []) b) := by
  let t := last (p [])
  have hm q : t q ∈ I := ((h.slopes []).peak q).mem
  have hp := (h.peak ha ((h.slopes []).peak a) w).maximum mem₁
  have hn := (h.peak hb ((h.slopes []).peak b) w).maximum mem₀
  have hm₁ := (h.slopes w).bound (hm s) (hm a) ((h.slopes []).anti has)
  have hm₂ := (h.slopes w).mono (hm b) (hm s) ((h.slopes []).anti hsb)
  unfold error
  dsimp only [t] at *
  linarith only [hp, hn, hm₁, hm₂, h.zero w,
    mul_nonneg (updates_mem w ha).1 (hm a).1,
    mul_nonneg (sub_nonneg.2 (updates_mem w hb).2) (sub_nonneg.2 (hm b).2)]

end IsCurve

section Ultramean

variable {ι : Type*} {p q : ι → ℝ → ℝ} {u : Ultrafilter ι} {P Q : ℝ → ℝ} {b : Bool}

private theorem peak_limit
    (hp : ∀ x ∈ I, Tendsto (fun i => p i x) (u : Filter ι) (𝓝 (P x)))
    {s : ι → ℝ} {S : ℝ} (hs : Tendsto s (u : Filter ι) (𝓝 S))
    {x : ℝ} (hx : x ∈ I)
    (h : ∀ᶠ i in (u : Filter ι), Peak (p i) (s i) x) : Peak P S x := by
  refine ⟨hx, fun {y} hy => ?_⟩
  apply le_of_tendsto_of_tendsto ((hp y hy).sub (hs.mul_const y)) ((hp x hx).sub (hs.mul_const x))
  exact h.mono fun _ hi => hi.maximum hy

theorem step_limit
    (hp : ∀ x ∈ I, Tendsto (fun i => p i x) (u : Filter ι) (𝓝 (P x)))
    (hq : ∀ x ∈ I, Tendsto (fun i => q i x) (u : Filter ι) (𝓝 (Q x)))
    (h : ∀ᶠ i in (u : Filter ι), Step (p i) (q i) b) :
    Step P Q b := by
  intro x hx
  obtain ⟨s, hs⟩ : ∃ s : ι → ℝ, ∀ᶠ i in (u : Filter ι),
      s i ∈ I ∧ Peak (p i) (s i) x ∧ Peak (q i) (updates [b] (s i)) x :=
    Eventually.choice (h.mono fun _ hi => hi x hx)
  have hmap : (u.map s : Filter ℝ) ≤ 𝓟 I :=
    le_principal_iff.mpr (show ∀ᶠ i in (u : Filter ι), s i ∈ I from hs.mono fun _ hi => hi.1)
  obtain ⟨S, hS, hlim⟩ := isCompact_Icc.ultrafilter_le_nhds _ hmap
  exact ⟨S, hS, peak_limit hp hlim hx (hs.mono fun _ hi => hi.2.1),
    peak_limit hq ((updates_continuous [b]).continuousAt.tendsto.comp hlim)
      hx (hs.mono fun _ hi => hi.2.2)⟩

end Ultramean

/-- A lower support bound on the first half from the mean slope
on the second half. -/
theorem peak_one_of_double {p q : ℝ → ℝ} (h : HasSlopes q)
    (hp : ∀ x ∈ I, p x = 2 * q (x / 2))
    {s : ℝ} (hs : s ≤ 2 * (q 1 - q (1 / 2))) : Peak p s 1 := by
  obtain ⟨a, -, ha⟩ := h (1 / 2) (by constructor <;> norm_num)
  have ge : s ≤ a := by linarith only [hs, ha.maximum mem₁]
  refine ⟨mem₁, fun {x} hx => ?_⟩
  have hm : x / 2 ∈ I := by obtain ⟨_, _⟩ := hx; constructor <;> linarith
  rw [hp _ hx, hp _ mem₁]
  linarith only [ha.left hm (by linarith only [hx.2]) ge]

end OAI.NumberTheory.Langlands.Polarize
