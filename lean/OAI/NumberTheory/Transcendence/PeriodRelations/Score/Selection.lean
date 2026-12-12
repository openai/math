module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Thermal
public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Volume
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit

/-!
# Selecting the cold world

For *every* fixed generator in a suitable class defined around ℚ, and every
fixed score schedule, we want the volumes in a cooling sequence to have
the correct cold value in the limit. We choose a net of prices.

The mean is finitely additive here, so we explain compatibility even as
the hub tends to infinity. At fixed temperature and with finitely many
tests, use compactness of prices. The conditions at the various hub
coordinates cohere: the volume expressions decrease along this ray, and
the upper comparison holds one-sidedly everywhere on the samples.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score

open Flat Presentation ThermalPrice Places

variable {v : Profile} {μ : Law}

/-- Test of a volume along a hub ray. -/
private structure Test (μ : Law) (v : Profile) where
  warm : ∀ t, Thermal t → ℝ
  cold : ℝ
  f : ℝ → ∀ t, Thermal t → ℝ
  g : ℝ → ℝ
  f_cont (h t : ℝ) : Continuous (f h t)
  f_anti (t : ℝ) (P : Thermal t) : Antitone (fun h => f h t P)
  f_limit (t : ℝ) (P : Thermal t) : Tendsto (fun h => f h t P) atTop (𝓝 (warm t P))
  g_limit : Tendsto g atTop (𝓝 cold)
  U : ℝ
  D : ℝ
  light (h t : ℝ) : SampleLogBounded (fun a : Sample v t => f h t a.P)
  upper (h t : ℝ) (a : Sample v t) : f h t a.P ≤ g h + t * U
  lower (h t : ℝ) (b : JointMean μ v t) : g h - t * D ≤ b.arch (fun a => f h t a.P)

private lemma finite_height {t : ℝ} (b : JointMean μ v t) (h : ℝ)
    (s : Finset (Test μ v)) :
    ∃ a : Sample v t, ∀ i ∈ s, i.g h + t * i.U - i.f h t a.P ≤
      t * (1 + ∑ j ∈ s, (j.U + j.D)) := by
  let r := t * (1 + ∑ j ∈ s, (j.U + j.D))
  let d (i : Test μ v) (a : Sample v t) := i.g h + t * i.U - i.f h t a.P
  suffices ∃ a, ∑ i ∈ s, d i a ≤ r by
    exact this.imp fun a ha i hi =>
      (Finset.single_le_sum (f := fun i => d i a)
        (fun j _ => sub_nonneg.mpr (j.upper h t a)) hi).trans ha
  by_contra! hn
  have hl := b.mono (SampleLogBounded.const r)
    (LogBoundedOn.sum (F := d) s (fun i _ => (SampleLogBounded.const _).sub (i.light h t)))
    (fun a => (hn a).le)
  rw [b.const, mean_sum] at hl
  have he : ∀ i, b.arch (d i) ≤ t * (i.U + i.D) := by
    intro i
    unfold d
    rw [mean_sub, b.const]
    linear_combination i.lower h t b
  have he' := hl.trans (Finset.sum_le_sum (fun i _ => he i))
  rw [← Finset.mul_sum] at he'
  exact (mul_lt_mul_of_pos_left (lt_add_of_pos_left _ zero_lt_one) b.tpos).not_ge he'

private lemma finite_batch {t : ℝ} (b : JointMean μ v t) (s : Finset (Test μ v)) :
    ∃ P : Thermal t, ∀ i ∈ s, i.warm t P ≤ i.cold + t * i.U ∧
      i.cold + t * i.U - i.warm t P ≤ t * (1 + ∑ j ∈ s, (j.U + j.D)) := by
  choose a ha using fun h => finite_height b h s
  let u := Ultrafilter.of (atTop : Filter ℝ)
  let P := (u.map fun h => (a h).P).lim
  have hc : Tendsto (fun h => (a h).P) u (𝓝 P) := Ultrafilter.le_nhds_lim _
  refine ⟨P, fun i hi => ?_⟩
  have hc' (h) : Tendsto (fun k => i.f h t (a k).P) u (𝓝 (i.f h t P)) :=
    ((i.f_cont h t).tendsto P).comp hc
  constructor
  · exact le_of_tendsto_of_tendsto' (i.f_limit t P) (i.g_limit.add_const _)
      (fun h => le_of_tendsto' (hc' h) (fun k => i.upper h t (a k)))
  · apply le_of_tendsto' ((i.f_limit t P).const_sub _)
    intro h
    apply le_of_tendsto (((i.g_limit.add_const _).mono_left (Ultrafilter.of_le _)).sub (hc' h))
    filter_upwards [Ultrafilter.of_le _ (eventually_ge_atTop h)] with k hk
    exact (sub_le_sub_left (i.f_anti t (a k).P hk) _).trans (ha k i hi)

private lemma batch_limit (h : Source v μ) (s : Finset (Test μ v)) :
    ∃ u : Ultrafilter (Σ t : ℝ, Thermal t),
      Tendsto (fun r : Σ t : ℝ, Thermal t => r.1) u (𝓝 0) ∧
      ∀ i ∈ s, Tendsto (fun r : Σ t : ℝ, Thermal t => i.warm r.1 r.2) u (𝓝 i.cold) := by
  let t (n : ℕ) := 1 / (n + 1 : ℝ)
  choose P hP using fun n => finite_batch ((h (t n) (by unfold t; positivity)).some) s
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have ht : Tendsto t u (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  refine ⟨u.map (fun n => ⟨t n, P n⟩), ?_, fun i hi => ?_⟩
  · exact fun _ hh => ht hh
  have ht' : Tendsto (fun n => i.cold + t n * i.U) u (𝓝 i.cold) := by
    simpa using (ht.mul_const i.U).const_add i.cold
  suffices Tendsto (fun n => i.warm (t n) (P n)) u (𝓝 i.cold) from fun _ hh => this hh
  have hl (n) := sub_le_comm.mp (hP n i hi).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ht' hl (fun n => (hP n i hi).1)
  simpa using ht'.sub (ht.mul_const (1 + ∑ j ∈ s, (j.U + j.D)))

private lemma simultaneous (h : Source v μ) :
    ∃ u : Ultrafilter (Σ t : ℝ, Thermal t),
      Tendsto (fun r : Σ t : ℝ, Thermal t => r.1) u (𝓝 0) ∧
      ∀ i : Test μ v,
        Tendsto (fun r : Σ t : ℝ, Thermal t => i.warm r.1 r.2) u (𝓝 i.cold) := by
  choose u hu hi using batch_limit h
  let w := Ultrafilter.of (atTop : Filter (Finset (Test μ v)))
  refine ⟨w.bind u, ?_, fun i => ?_⟩
  · intro s hs
    exact Eventually.of_forall (f := ↑w) (fun j => hu j hs)
  · intro s hs
    have hmem : ∀ᶠ j in (w : Filter (Finset (Test μ v))), i ∈ j :=
      Ultrafilter.of_le _ (eventually_finset_mem_atTop i)
    exact hmem.mono (fun j hj => hi j i hj hs)

section
variable {X : Type} {L : Layout Plane X}

/-- Conjugation amounts to local phases. -/
def PhaseStable (L : Layout Plane X) (T : X → ℂ) : Prop :=
  ∀ σ : Arch, ∃ m : X → ℂ, L.Pure m ∧ (∀ x, ‖m x‖ = 1) ∧ ∀ x, σ (T x) = m x * T x

namespace PhaseStable

variable [Fintype X] {T : X → ℂ}

lemma eu_eq (h : PhaseStable L T) (σ : Arch) : eu (σ ∘ T) = eu T := by
  obtain ⟨m, -, hm, he⟩ := h σ
  exact le_antisymm (eu_mono (by simp [he, hm]))
    (eu_mono (by simp [he, hm]))

variable [Nonempty X] {t : ℝ}

lemma thermal_eq (h : PhaseStable L T) (σ : Arch) (P : Thermal t) (s : X → ℝ) :
    P.log L (weigh t (σ ∘ T) s) = P.log L (weigh t T s) := by
  obtain ⟨m, hm, hn, he⟩ := h σ
  apply congrArg Real.log
  have hT : weigh t (σ ∘ T) s = (fun x => m x * weigh t T s x) := by
    ext; simp [weigh, he, mul_left_comm]
  rw [hT]
  refine le_antisymm (P.mask hm (fun x => (hn x).le) _) ?_
  have hnz : ∀ x, m x ≠ 0 := fun x => norm_ne_zero_iff.mp (by rw [hn]; simp)
  simpa [hnz] using P.mask (hm.hom (invMonoidHom (α := ℂ))) (by simp [hn])
    (fun x => m x * weigh t T s x)

lemma upper (h : PhaseStable L T) (a : Sample v t) {s} (hs : IsScore L s) :
    a.P.log L (weigh t T s) ≤ fee v L T s + t * Real.log (eu T) := by
  rw [← h.thermal_eq a.σ, ← h.eu_eq a.σ]
  exact thermal_upper a.friendly hs T

lemma light (h : PhaseStable L T) {s} (hs : IsScore L s) :
    SampleLogBounded (fun a : Sample v t => a.P.log L (weigh t T s)) := by
  simpa only [h.thermal_eq] using light_thermal (v := v) (t := t) hs T

lemma lower (h : PhaseStable L T) (b : JointMean μ v t) {s} (hs : IsScore L s) (hT : T ≠ 0) :
    fee v L T s - t * μ.fin (fun w => (Place.fin w).lmax T) ≤
      b.arch (fun a => a.P.log L (weigh t T s)) := by
  rw [sub_le_iff_le_add]
  simpa only [h.thermal_eq] using bath_lower b hs hT

end PhaseStable
end

end OAI.NumberTheory.Transcendence.PeriodRelations.Score

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Gen

open Flat ThermalPrice Places Score

variable {X : Type}

/-- Conjugation amounts to local phases on the ports. -/
def Firm (g : Gen X) : Prop :=
  ∀ σ : Arch, ∃ d : g.portLayout.port → ℂ, g.portLayout.net.Pure d ∧ (∀ j, ‖d j‖ = 1) ∧
    ∀ x j, σ (g.mat x j) = d j * g.mat x j

lemma Firm.phaseStable {g : Gen X} (hg : g.Firm) (p) :
    PhaseStable (g.portLayout.scene p X) (vec g.mat) := by
  intro σ
  obtain ⟨d,hd,hn,he⟩ := hg σ
  exact ⟨fun z => d z.2, (hd.map wall).pull (Layout.local_snd _ _),
    fun _ => hn _, fun _ => he _ _⟩

/-- Exponentially weighted generator, applying `Score.weigh` on columns. -/
@[implicit_reducible] def thaw (g : Gen X) (t : ℝ) (s : g.portLayout.port → ℝ) : Gen X where
  portLayout := g.portLayout
  mat := Matrix.of fun (x : X) (j : g.portLayout.port) => (Real.exp (s j / t) : ℂ) * g.mat x j
  surj := by
    intro u
    obtain ⟨w, rfl⟩ := g.surj u
    refine ⟨fun j => (Real.exp (s j / t) : ℂ)⁻¹ * w j, ?_⟩
    ext x
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    rw [Matrix.of_apply, mul_mul_mul_comm, mul_inv_cancel₀, one_mul]
    exact_mod_cast Real.exp_ne_zero _

@[simp] lemma thaw_mat (g : Gen X) (t : ℝ) (s) (x : X) (j : g.portLayout.port) :
    (g.thaw t s).mat x j = (Real.exp (s j / t) : ℂ) * g.mat x j := rfl

lemma thaw_zero (g : Gen X) (t : ℝ) : g.thaw t 0 = g := by cases g; simp [thaw]; rfl

variable [Fintype X]

lemma thaw_fee [Nonempty X] (g : Gen X) (t : ℝ) (s : g.portLayout.port → ℝ)
    (P : Thermal t) (side : Side) (h : ℝ) :
    (g.thaw t s).fee ⟨t,P,side⟩ h =
      P.log (g.portLayout.scene (side.hub h) X) (weigh t (vec g.mat) (fun z => s z.2))
        - (h + t/2) * Real.log (Fintype.card X) :=
  fee_eq ..

variable {g : Gen X} {s : g.portLayout.port → ℝ} {t : ℝ} {v : Profile}

lemma Firm.fee_le [Nonempty X] (hg : g.Firm) (hs : IsScore g.portLayout.net s)
    (a : Sample v t) (side : Side) (h : ℝ) :
    (g.thaw t s).fee ⟨t,a.P,side⟩ h ≤
      (Score.fee v (g.portLayout.scene (side.hub h) X) (vec g.mat) (fun z => s z.2)
        - h * Real.log (Fintype.card X))
      + t * (Real.log (eu (vec g.mat)) - Real.log (Fintype.card X) / 2) := by
  rw [thaw_fee]
  linear_combination (hg.phaseStable (side.hub h)).upper a (g.portLayout.score_scene hs _ _)

lemma Firm.vol_le [Nonempty X] (hg : g.Firm) (hv : v.Tight) (hs : IsScore g.portLayout.net s)
    (a : Sample v t) (side : Side) :
    (g.thaw t s).vol ⟨t,a.P,side⟩ ≤ g.coldVolume v side s +
      t * (Real.log (eu (vec g.mat)) - Real.log (Fintype.card X) / 2) :=
  le_of_tendsto_of_tendsto' (tends_fee ..) ((g.tendsto_coldVolume hv hs side).add_const _)
    (hg.fee_le hs a side)

private def test [Nonempty X] (μ : Law) (hv : v.Tight) (hg : g.Firm)
    (hs : IsScore g.portLayout.net s) (side : Side) : Test μ v where
  warm t P := (g.thaw t s).vol ⟨t,P,side⟩
  cold := g.coldVolume v side s
  f h t P := (g.thaw t s).fee ⟨t,P,side⟩ h
  g h := Score.fee v (g.portLayout.scene (side.hub h) X) (vec g.mat) (fun z => s z.2)
        - h * Real.log (Fintype.card X)
  f_cont h t := by
    simp only [thaw_fee]
    exact (Thermal.continuous_log ..).sub continuous_const
  f_anti _ _ := fee_anti _ _
  f_limit _ _ := tends_fee _ _
  g_limit := g.tendsto_coldVolume hv hs side
  U := Real.log (eu (vec g.mat)) - Real.log (Fintype.card X) / 2
  D := μ.fin (fun w => (Place.fin w).lmax (vec g.mat)) + Real.log (Fintype.card X) / 2
  light h t := by
    simp only [thaw_fee]
    exact ((hg.phaseStable _).light (g.portLayout.score_scene hs _ _)).sub (SampleLogBounded.const _)
  upper _ _ _ := hg.fee_le hs _ _ _
  lower h t b := by
    simp only [thaw_fee, mean_sub, b.const]
    linear_combination (hg.phaseStable (side.hub h)).lower b (g.portLayout.score_scene hs _ _) g.vec_ne

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Gen

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Flat Presentation ThermalPrice Places

/-- A selected cold limit simultaneously valid on phase-stable generators. -/
structure ColdLimit (v : Profile) where
  ι : Type
  U : Ultrafilter ι
  t : ι → ℝ
  price : ∀ i, Thermal (t i)
  zero : Tendsto t U (𝓝 0)
  vol {X : Type} [Fintype X] (g : Gen X) (hg : g.Firm) {s}
    (hs : IsScore g.portLayout.net s) (side : Side) :
      Tendsto (fun i => (g.thaw (t i) s).vol ⟨_, price i, side⟩)
        U (𝓝 (g.coldVolume v side s))

theorem ColdLimit.nonempty {v : Profile} {μ : Law}
    (hv : v.Tight) (h : Source v μ) : Nonempty (ColdLimit v) := by
  obtain ⟨u,hu,he⟩ := simultaneous h
  let e := equivShrink.{0} (Σ t : ℝ, Thermal t)
  have hback : Tendsto (⇑e.symm) (u.map e : Filter _) (u : Filter (Σ t : ℝ, Thermal t)) := by
    change Tendsto _ (map e ↑u) _
    rw [tendsto_map'_iff]
    simpa using tendsto_id
  refine ⟨⟨_, u.map e, fun i => (e.symm i).1, fun i => (e.symm i).2, hu.comp hback, ?_⟩⟩
  intro X _ g hg s hs side
  rcases isEmpty_or_nonempty X with hX | hX
  · simp only [Gen.vol_empty, Gen.coldVolume_empty]
    exact tendsto_const_nhds
  · exact (he (Gen.test μ hv hg hs side)).comp hback

end OAI.NumberTheory.Transcendence.PeriodRelations.Score
