module

public import OAI.Probability.Langlands.Amal.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Reading events by slot tests
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

open Filter
open scoped Topology

abbrev Moment := ℕ × ℕ

/-- First choose amplification scale k large, then factorization depth n
large relative to k. -/
def late : Filter Moment :=
  atTop.bind (fun k => atTop.map (fun n => (k,n)))

theorem eventually_late {p : Moment → Prop} :
    (∀ᶠ i in late, p i) ↔ ∀ᶠ k in atTop, ∀ᶠ n in atTop, p (k,n) := Iff.rfl

instance : late.NeBot := by
  constructor
  intro h
  have hfalse : ∀ᶠ _ in late, False := by rw [h]; simp
  exact (eventually_late.mp hfalse).exists.choose_spec.exists.choose_spec

open Alg Slots
variable {Λ κ ι : Type} {A : Ac.{0}} [Abel A] [Measured A]
local notation "S" => Slots Λ κ
local notation "K" => Cube S A

/-- Drop colors on rank law cube. -/
def project (i : ι ↪ κ) (z : K) : Cube (Slots Λ ι) A :=
  ⟨fun t => z.val (t.push (color i))⟩

theorem obs_project (i : ι ↪ κ) (t : Test (Slots Λ ι) A) (z : K) :
    obs t (project i z) = obs (t.push (color i)) z := rfl

@[fun_prop] theorem continuous_project (i : ι ↪ κ) :
    Continuous (project i : K → _) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro t
  exact (continuous_apply (t.push (color i))).comp Cube.homeo.continuous

variable [Tensor A]

structure Probe (event : Set K) (p : Moment → Test S A) : Prop where
  measurable : MeasurableSet event
  sharp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in late, ∀ z ∈ event, CleanLaw z → 1-ε ≤ obs (p i) z
  guard :
    ∃ b : ℕ → K → ℝ,
      (∀ k, Continuous (b k)) ∧ (∀ k z, b k z ∈ Set.Icc 0 1) ∧
      (∀ z, CleanLaw z →
        Tendsto (fun k => b k z) atTop (𝓝 (event.indicator (fun _ => (1:ℝ)) z))) ∧
      (∀ k n, Depth (b k) n (p (k,n)).f)

theorem law_project (i : ι ↪ κ) (W : World A) (T : Env S W.B) :
    project i (T.law W) = (T.pull (color i)).law W := by
  refine cube_ext fun t => ?_
  change T.rk W (Alg.push _ t.f) / _ = _
  rw [Env.rk_push]; rfl

theorem CleanLaw.project {z : K} (h : CleanLaw z) (i : ι ↪ κ) :
    CleanLaw (Amal.project i z) := by
  obtain ⟨W,T,h,rfl⟩ := h
  exact ⟨W,_,h.color i,(law_project i W T).symm⟩

theorem Depth.lift (i : ι ↪ κ) {b : Cube (Slots Λ ι) A → ℝ} {X : A} {n : ℕ}
    {f : Arr (Slots Λ ι) X X} (h : Depth b n f) :
    Depth (b ∘ project i) n (Alg.push (color i) f) := by
  induction n generalizing f with
  | zero =>
    intro W T
    rw [Env.rk_push, Function.comp_apply, law_project]
    exact h W _
  | succ n ih =>
    obtain ⟨g,k,rfl,hg,hk⟩ := h
    exact ⟨_,_,Alg.push_seq ..,ih hg,ih hk⟩

theorem Probe.lift {s : Set (Cube (Slots Λ ι) A)} {p} (h : Probe s p) (i : ι ↪ κ) :
    Probe (project i ⁻¹' s) (fun j => (p j).push (color i)) where
  measurable := h.measurable.preimage (continuous_project i).measurable
  sharp ε hε := by
    filter_upwards [h.sharp ε hε] with j hj z hz c
    exact hj (project i z) hz (c.project i)
  guard := by
    obtain ⟨b,hc,hr,ht,hd⟩ := h.guard
    exact ⟨fun k => b k ∘ project i,
      fun k => (hc k).comp (continuous_project i), fun k _ => hr k _,
      fun z c => ht _ (c.project i), fun k n => (hd k n).lift i⟩

theorem Env.rk_zip_le {X Y : A} (hx : len A X = 1) (hy : len A Y = 1)
    (W : World A) (T : Env S W.B) (f : Arr S X X) (g : Arr S Y Y) :
    T.rk W (zip f g) ≤ min (T.rk W f) (T.rk W g) := by
  have e := zip_seq f (aid _) (aid _) g
  rw [Mor.seq_aid, Mor.aid_seq] at e
  rw [e]
  refine le_min ((T.rk_seq_le_left W _ _).trans_eq ?_) ((T.rk_seq_le_right W _ _).trans_eq ?_)
  · rw [Env.rk_zip_aid, hy, mul_one]
  · rw [Env.rk_aid_zip, hx, one_mul]

theorem Depth.zip_with {X Y : A} (hx : len A X = 1) (hy : len A Y = 1)
    {b₁ b₂ b : K → ℝ} (h : ∀ z, min (b₁ z) (b₂ z) ≤ b z)
    {n} {f : Arr S X X} {g : Arr S Y Y}
    (hf : Depth b₁ n f) (hg : Depth b₂ n g) :
    Depth b n (zip f g) := by
  induction n generalizing f g with
  | zero =>
    intro W T
    apply (T.rk_zip_le hx hy W f g).trans
    rcases min_le_iff.mp (h (T.law W)) with h'|h'
    · exact min_le_of_left_le ((hf W T).trans (mul_le_mul_of_nonneg_right h' T.mass_nonneg))
    · exact min_le_of_right_le ((hg W T).trans (mul_le_mul_of_nonneg_right h' T.mass_nonneg))
  | succ n ih =>
    obtain ⟨_,_,rfl,h₁,h₂⟩ := hf
    obtain ⟨_,_,rfl,h₃,h₄⟩ := hg
    exact ⟨_,_,zip_seq ..,ih h₁ h₃,ih h₂ h₄⟩

theorem Depth.aid {X : A} (hx : len A X = 1) (n : ℕ) :
    Depth (fun _ => 1) n (aid (obj S X)) := by
  induction n with
  | zero =>
    intro W T
    rw [Env.rk_aid, hx, one_mul, mul_one]
  | succ n ih => exact ⟨_,_,(Mor.aid_seq _).symm,ih,ih⟩

section
variable [TensorMeasured A]

@[instance_reducible] def Test.zip (t u : Test S A) : Test S A where
  obj := t.obj ⊗ₒ u.obj
  len_one := by simp
  f := Alg.zip t.f u.f

@[instance_reducible] def Test.start : Test S A :=
  ⟨tUnit A, len_tUnit A, aid _⟩

theorem CleanLaw.start {z : K} (h : CleanLaw z) : obs .start z = 1 := by
  obtain ⟨W,T,h,rfl⟩ := h
  rw [T.obs_law W h.norm]
  simp [Test.start, h.norm]

theorem CleanLaw.zip {z : K} (h : CleanLaw z) (t u : Test S A) :
    obs (t.zip u) z = obs t z * obs u z := by
  obtain ⟨W,T,h,rfl⟩ := h
  rw [T.obs_law W h.norm, T.obs_law W h.norm, T.obs_law W h.norm]
  exact h.rk_zip t.f u.f

theorem CleanLaw.zip_ge {z : K} (h : CleanLaw z) {ε : ℝ} {t u : Test S A}
    (ht : 1-ε/2 ≤ obs t z) (hu : 1-ε/2 ≤ obs u z) :
    1-ε ≤ obs (t.zip u) z := by
  rw [h.zip]
  linarith only [ht, hu, mul_nonneg (sub_nonneg.mpr (obs_le_one t z))
    (sub_nonneg.mpr (obs_le_one u z))]

namespace Probe

theorem univ : Probe (Set.univ : Set K) (fun _ => .start) where
  measurable := MeasurableSet.univ
  sharp ε hε := Eventually.of_forall (fun _ z _ c => c.start ▸ sub_le_self _ hε.le)
  guard := ⟨fun _ _ => 1, fun _ => continuous_const, by simp,
    fun z _ => by rw [Set.indicator_of_mem (Set.mem_univ z)]; exact tendsto_const_nhds,
    fun _ n => Depth.aid (len_tUnit A) n⟩

theorem inter {s t : Set K} {p q} (h : Probe s p) (h' : Probe t q) :
    Probe (s ∩ t) (fun i => (p i).zip (q i)) where
  measurable := h.measurable.inter h'.measurable
  sharp ε hε := by
    filter_upwards [h.sharp _ (half_pos hε), h'.sharp _ (half_pos hε)] with i hp hq z hz c
    exact c.zip_ge (hp z hz.1 c) (hq z hz.2 c)
  guard := by
    obtain ⟨b,hc,hr,ht,hd⟩ := h.guard
    obtain ⟨b',hc',hr',ht',hd'⟩ := h'.guard
    refine ⟨fun k z => min (b k z) (b' k z), fun k => (hc k).min (hc' k),
      fun k z => ⟨le_min (hr k z).1 (hr' k z).1,min_le_of_left_le (hr k z).2⟩,
      ?_, fun k n => Depth.zip_with (Test.len_one _) (Test.len_one _) (fun _ => le_rfl)
        (hd k n) (hd' k n)⟩
    intro z c
    have he : (s ∩ t).indicator (fun _ => (1:ℝ)) z =
        min (s.indicator (fun _ => 1) z) (t.indicator (fun _ => 1) z) := by
      by_cases z ∈ s <;> by_cases z ∈ t <;> simp [Set.indicator, *]
    rw [he]
    exact (ht z c).min (ht' z c)

end Probe

theorem Compression.deep (h : Compression Λ κ A) (t : Test S A)
    {u ε : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hε : 0 < ε) (n : ℕ) :
    ∃ s : Test S A,
      Depth (fun z => min 1 (obs t z / u)) n s.f ∧
      ∀ z, CleanLaw z → u ≤ obs t z → 1-ε ≤ obs s z := by
  induction n generalizing ε with
  | zero =>
    obtain ⟨s,hs⟩ := h t u ε hu hu' hε
    refine ⟨s, fun W T => ?_, ?_⟩
    · dsimp only
      rcases le_total 1 (obs t (T.law W) / u) with h₁ | h₁
      · rw [min_eq_left h₁, one_mul]
        exact T.rk_test_le W s
      · rw [min_eq_right h₁, div_mul_eq_mul_div, le_div_iff₀ hu, ← T.rk_obs W]
        exact (hs W T).1
    · rintro _ ⟨W,T,h,rfl⟩
      rw [T.obs_law W h.norm, T.obs_law W h.norm]
      exact (hs W T).2 h
  | succ n ih =>
    obtain ⟨s,d,hs⟩ := ih (half_pos hε)
    refine ⟨s.zip s, ?_, fun z c ht => c.zip_ge (hs z c ht) (hs z c ht)⟩
    have e := zip_seq s.f (aid _) (aid _) s.f
    rw [Mor.seq_aid, Mor.aid_seq] at e
    have d' := Depth.aid (Λ := Λ) (κ := κ) s.len_one n
    exact ⟨_,_,e,
      Depth.zip_with s.len_one s.len_one (fun _ => min_le_left _ _) d d',
      Depth.zip_with s.len_one s.len_one (fun _ => min_le_right _ _) d' d⟩

private theorem Test.power (t : Test S A) (k : ℕ) :
    ∃ s : Test S A, ∀ z, CleanLaw z → obs s z = obs t z ^ k := by
  induction k with
  | zero => exact ⟨.start,fun z c => by rw [c.start,pow_zero]⟩
  | succ k ih =>
    obtain ⟨s,h⟩ := ih
    exact ⟨s.zip t, fun z c => by rw [c.zip, h z c, pow_succ]⟩

theorem Compression.threshold (h : Compression Λ κ A) (t : Test S A)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ p, Probe {z | u ≤ obs t z} p := by
  choose w hw using Test.power t
  have he : Tendsto (fun k : ℕ => (1/2 : ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose p dp hp using fun k => h.deep (w k) (pow_pos hu k) (pow_le_one₀ hu.le hu')
    (pow_pos (show (0:ℝ)<1/2 by norm_num) k)
  refine ⟨fun i => p i.1 i.2, measurableSet_le measurable_const (continuous_obs t).measurable,
    ?_, ?_⟩
  · intro ε hε
    rw [eventually_late]
    filter_upwards [he.eventually (ge_mem_nhds hε)] with k hk
    refine Eventually.of_forall (fun n z hz c => (sub_le_sub_left hk _).trans (hp k n z c ?_))
    rw [hw k z c]
    exact pow_le_pow_left₀ hu.le hz _
  · refine ⟨fun k z => min 1 (obs (w k) z / u ^ k), fun k => ?_, fun k z => ?_, ?_, dp⟩
    · exact continuous_const.min ((continuous_obs _).div_const _)
    · exact ⟨le_min zero_le_one (div_nonneg (obs_nonneg _ _) (pow_nonneg hu.le _)),min_le_left ..⟩
    · intro z c
      simp_rw [hw _ z c, ← div_pow]
      by_cases hz : u ≤ obs t z
      · rw [Set.indicator_of_mem (by exact hz)]
        have hr (k : ℕ) : 1 ≤ (obs t z / u) ^ k :=
          one_le_pow₀ ((one_le_div hu).mpr hz)
        simp_rw [min_eq_left (hr _)]
        exact tendsto_const_nhds
      · rw [Set.indicator_of_notMem (by exact hz)]
        have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
          (div_nonneg (obs_nonneg t z) hu.le) ((div_lt_one hu).mpr (not_le.mp hz))
        simpa using ((tendsto_const_nhds (x := (1:ℝ))).min ht)

end

open MeasureTheory

variable {raw : Cube (Slots Λ κ) A} (s : Spectrum raw)

theorem Spectrum.bound {E : Set K} (hm : MeasurableSet E) {ε : ℝ} (hε : 0 ≤ ε)
    (t : Test S A) (h : ∀ z ∈ E, CleanLaw z → 1-ε ≤ obs t z) :
    s.μ.real E - ε ≤ obs t raw := by
  apply le_trans _ (s.lower t)
  rw [← integral_indicator_one hm,
    ← show ∫ _ : K, ε ∂s.μ = ε from by simp]
  have hi : Integrable (E.indicator (1 : K → ℝ)) s.μ :=
    (integrable_const _).indicator hm
  rw [← integral_sub hi (integrable_const _)]
  apply integral_mono_ae (hi.sub (integrable_const _))
    ((continuous_obs _).integrable_of_hasCompactSupport (.of_compactSpace _))
  filter_upwards [s.full] with z hz
  change E.indicator _ z - ε ≤ _
  by_cases he : z ∈ E
  · rw [Set.indicator_of_mem he]; exact h z he (s.clean z hz)
  · rw [Set.indicator_of_notMem he]; exact (sub_nonpos.mpr hε).trans (obs_nonneg t z)

theorem Spectrum.capture {E : Set K} {p} (h : Probe E p) :
    Tendsto (fun i => obs (p i) raw) late (𝓝 (s.μ.real E)) := by
  obtain ⟨b,hc,hr,ht,hd⟩ := h.guard
  have hu : Tendsto (fun k => ∫ z, b k z ∂s.μ) atTop (𝓝 (s.μ.real E)) := by
    rw [← integral_indicator_one h.measurable]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (hc k).aestronglyMeasurable) (integrable_const _)
    · intro k
      exact Eventually.of_forall (fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hr k z).1]; exact (hr k z).2)
    · exact s.full.mono (fun z hz => ht z (s.clean z hz))
  rw [tendsto_order]
  constructor
  · intro x hx
    have he := half_pos (sub_pos.mpr hx)
    filter_upwards [h.sharp _ he] with i hi
    exact lt_of_lt_of_le (by linarith only [hx]) (s.bound h.measurable he.le (p i) hi)
  · intro x hx
    have he := half_pos (sub_pos.mpr hx)
    rw [eventually_late]
    filter_upwards [hu.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))] with k hk
    filter_upwards [s.upper (hc k) _ he] with n hn
    exact (hn _ (hd k n)).trans_lt (by linarith only [hk])

theorem Probe.clean_capture {E : Set K} {p} (h : Probe E p) {z} (hz : CleanLaw z) :
    Tendsto (fun i => obs (p i) z) late (𝓝 (E.indicator (fun _ => (1:ℝ)) z)) := by
  rw [tendsto_order]
  constructor
  · by_cases he : z ∈ E
    · rw [Set.indicator_of_mem he]
      intro x hx
      change x < 1 at hx
      filter_upwards [h.sharp _ (half_pos (sub_pos.mpr hx))] with i hi
      exact lt_of_lt_of_le (by linarith only [hx]) (hi z he hz)
    · rw [Set.indicator_of_notMem he]
      exact fun x hx => Eventually.of_forall (fun _ => hx.trans_le (obs_nonneg _ _))
  · obtain ⟨b,-,-,ht,hd⟩ := h.guard
    intro x hx
    rw [eventually_late]
    filter_upwards [(ht z hz).eventually (gt_mem_nhds hx)] with k hk
    refine Eventually.of_forall (fun n => lt_of_le_of_lt ?_ hk)
    obtain ⟨W,T,hT,rfl⟩ := hz
    have hbound := (hd k n).bound W T
    rw [hT.norm, mul_one, ← T.obs_law W hT.norm] at hbound
    exact hbound

theorem Spectrum.mixed [TensorMeasured A] {E : Set K} {p} (h : Probe E p) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ ij in late ×ˢ late, s.μ.real E - ε ≤ obs ((p ij.1).zip (p ij.2)) raw := by
  have hs := h.sharp _ (half_pos hε)
  filter_upwards [tendsto_fst.eventually hs, tendsto_snd.eventually hs] with ij hi hj
  apply s.bound h.measurable hε.le
  intro z hz c
  exact c.zip_ge (hi z hz c) (hj z hz c)

end OAI.Probability.Langlands.Amal
