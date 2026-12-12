module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PreparedGeometry
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Disk


@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Arena RecoveryOrders Filter
open scoped Alphabet Topology

variable [Digit] [OperatorBounds] [Stabilize.{1,1}]
  {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  {r : RecoveryOrders G F S} [∀ X, WSpace (Dome F.C S X)]
  (h : r.Hot)
  {Y : Type} [Alphabet Y] [AddCommGroup Y]

variable {P : SeedTable} (d : SeedPreparation P Y)
include h

lemma RecoveryOrders.Hot.center_via (q : Probe Y)
    {t J : ℝ} {y : A Y}
    (test : dist (thaw G J y) ((q.topper J t).eval G) = dist y (q.reading A t)) :
    Tendsto (fun c => dist (r.target d J c y) (r.score d J t c.n q) / uMac F.k c.n)
      r.season.L (𝓝 (q.sought F.k t y)) := by
  have w := h.promises.dist_lim (r.season.plays_act (thaw G J y))
    (h.plays_dress (q.topper J t))
  rw [test] at w
  simp only [target, score, dist_adorn, mac, div_mul_eq_div_div]
  exact w.div_const _

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open OAI.NumberTheory.Transcendence.Schanuel Presentation CAT Circuit ShiftedLattice Filter FourierGates VolumeComparison Arena
open scoped Topology

variable [Digit] [OriginalSpaceLaws] [Arena.Facts]
    {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {Y : Type} [AddCommGroup Y] [Alphabet Y]
    (I : F.SynchronizedShift F.A)

structure DiskAt (T S : ℝ) (y : ℂ → F.A Y) : Prop where
  holo : WHolo y (specDom S)
  caps : ∀ s ∈ specDom S, Caps 0 T (y s)

variable {T S J : ℝ} {y : ℂ → F.A Y}
    (hy : DiskAt T S y)
    (hJ : 0 ≤ J)

include hy hJ in
lemma DiskAt.thawed :
    ContinuousOn (fun s => thaw I.G J (y s)) (specDom S) :=
  (I.G.continuousOn_record _).comp
    ((F.A.isometry_shift J).continuous.comp_continuousOn hy.holo.continuousOn)
    (fun _ hs => thaw_input hJ (hy.caps _ hs))

variable {P : SeedTable} (d : SeedPreparation P Y) (M : ℕ → Reg F.ι)
local notation "r" => fest I M

include hy hJ

lemma DiskAt.target (b : (r).Cast) :
    ContinuousOn (fun s => (r).target d J b (y s)) (specDom S) :=
  ((r).isometry_adorn d b.n).continuous.comp_continuousOn
    (CoreState.isometry_val.continuous.comp_continuousOn
      (b.act.continuous.comp_continuousOn (hy.thawed I hJ)))

lemma DiskAt.target_uniform (h : 1 < F.k) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b in I.season.L, ∀ s ∈ specDom S, ∀ z ∈ specDom S,
      dist ((r).target d J b (y s)) ((r).target d J b (y z)) / uMac F.k b.n ≤
        dist (y s) (y z) / √(Real.log F.k) + δ := by
  have v := Real.sqrt_pos.mpr (Real.log_pos h)
  have hs : IsCompact (specDom S) := isCompact_closedBall ..
  filter_upwards [ (I.promises.picture Y).compact
    (hs.image_of_continuousOn (hy.thawed I hJ)) (mul_pos hδ v) ] with b pb
  intro s hs z hz
  have hb := (abs_lt.mp (pb _ ⟨s,hs,rfl⟩ _ ⟨z,hz,rfl⟩)).2
  rw [dist_thaw I.G hJ (hy.caps s hs) (hy.caps z hz)] at hb
  rw [RecoveryOrders.target, RecoveryOrders.target, RecoveryOrders.dist_adorn, CoreState.isometry_val.dist_eq,
      RecoveryOrders.mac, ← div_div, div_le_iff₀ v, add_mul, div_mul_cancel₀ _ v.ne']
  exact le_of_lt (sub_lt_iff_lt_add'.mp hb)

lemma DiskAt.target_close (h : 1 < F.k)
    {f : Spin → ℂ} (hf : Continuous f) (hm : ∀ θ, f θ ∈ specDom S)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ᶠ b in I.season.L, ∀ θ θ' : Spin, dist θ θ' ≤ ρ →
      dist ((r).target d J b (y (f θ))) ((r).target d J b (y (f θ'))) /
        uMac F.k b.n ≤ δ := by
  have v := Real.sqrt_pos.mpr (Real.log_pos h)
  obtain ⟨r',hr,small⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (hy.holo.continuousOn.comp_continuous hf hm))
    _ (mul_pos (half_pos hδ) v)
  refine ⟨_, half_pos hr, ?_⟩
  filter_upwards [hy.target_uniform I hJ d M h (half_pos hδ)] with b hb
  intro θ θ' le
  refine (hb _ (hm θ) _ (hm θ')).trans ?_
  have he := (div_le_iff₀ v).mpr (small (lt_of_le_of_lt le (half_lt_self hr))).le
  exact (add_le_add he le_rfl).trans_eq (add_halves δ)

open scoped Alphabet
omit hy hJ [AddCommGroup Y] [Arena.Facts]

lemma adorn_wholo {n : ℕ} {S : Set ℂ}
    {f : ℂ → AuxiliaryCompletion F.C F.Bin (F.page n Y)} (hf : WHolo f S) :
    WHolo (fun s => (r).adorn d n (f s)) S :=
  ((hf.map₂ (WHolo.const ..) PreservesInterpolation.wMap_pack).map
    (PreservesInterpolation.wMap_run _)).map₂ (WHolo.const ..) PreservesInterpolation.wMap_pack

lemma adorn_strip {n : ℕ} {x y : AuxiliaryCompletion F.C F.Bin (F.page n Y)}
    {L : ℝ} (h : Strip x y L) :
    Strip ((r).adorn d n x) ((r).adorn d n y) L := by
  rwa [RecoveryOrders.adorn, RecoveryOrders.adorn, LatticeAction.strip_pack_right,
    LatticeAction.strip_run, LatticeAction.strip_pack_right]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
