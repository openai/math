module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Distances
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.RatioBound
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskStretch
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Packing

/-!
# Two distances and sampling

We use quasisymmetric uniformization of the standard charts (`EdgeCharts`).
This gives

* locally bi-Hölder conformal coordinates;
* the uniform round geometry at all sufficiently small scales.

Cf. `FieldRecovery.DigitRing` (Tame smooth case) and `Well.WeakHarmonic`
(`hold_of_tile` for change between tiles).
Port some short chain calculations (`capped`) adapted from `DigitTailLaws`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology SurfaceMetric WeakCalculus
open scoped NNReal

section
variable {S S' X Y Z : Type*} [TopologicalSpace S] [TopologicalSpace S']
  [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  {x : S} {x' : S'} {f f' : S → X} {g g' : S → Y} {k : S → Z} {b : S' → S}

def Over (x : S) (f : S → X) (g : S → Y) : Prop :=
  ∃ C α : ℝ≥0, 0 < α ∧ ∃ D ∈ 𝓝 x, ∀ y ∈ D, ∀ z ∈ D,
    dist (f y) (f z) ≤ C * dist (g y) (g z) ^ (α : ℝ)

def ComparableGerms (x : S) (f : S → X) (g : S → Y) : Prop :=
  Over x f g ∧ Over x g f

lemma Over.trans (h : Over x f g) (h' : Over x g k) : Over x f k := by
  obtain ⟨C,α,ha,D,hd,h⟩ := h
  obtain ⟨B,β,hb,E,he,h'⟩ := h'
  refine ⟨C * B ^ (α:ℝ), β * α, mul_pos hb ha, _,inter_mem hd he,fun y hy z hz => ?_⟩
  rw [NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_rpow,mul_assoc,Real.rpow_mul dist_nonneg,
    ← Real.mul_rpow B.coe_nonneg (by positivity)]
  refine (h y hy.1 z hz.1).trans ?_
  gcongr
  exact h' y hy.2 z hz.2

lemma Over.comp (h : Over x f g) (hb : Tendsto b (𝓝 x') (𝓝 x)) :
    Over x' (f ∘ b) (g ∘ b) :=
  let ⟨C,α,ha,D,hd,h⟩ := h
  ⟨C,α,ha,b ⁻¹' D,hb hd, fun _ hy _ hz => h _ hy _ hz⟩

lemma Over.congr (h : Over x f g) (hf : f =ᶠ[𝓝 x] f') (hg : g =ᶠ[𝓝 x] g') :
    Over x f' g' := by
  obtain ⟨C,α,ha,D,hd,h⟩ := h
  refine ⟨C,α,ha,_,inter_mem hd (hf.and hg), fun y hy z hz => ?_⟩
  rw [←hy.2.1, ←hy.2.2, ←hz.2.1, ←hz.2.2]
  exact h _ hy.1 _ hz.1

lemma ComparableGerms.trans (h : ComparableGerms x f g) (h' : ComparableGerms x g k) : ComparableGerms x f k :=
  ⟨h.1.trans h'.1,h'.2.trans h.2⟩

lemma ComparableGerms.comp (h : ComparableGerms x f g) (hb : Tendsto b (𝓝 x') (𝓝 x)) :
    ComparableGerms x' (f ∘ b) (g ∘ b) :=
  ⟨h.1.comp hb,h.2.comp hb⟩

lemma ComparableGerms.congr (h : ComparableGerms x f g) (hf : f =ᶠ[𝓝 x] f') (hg : g =ᶠ[𝓝 x] g') :
    ComparableGerms x f' g' :=
  ⟨h.1.congr hf hg,h.2.congr hg hf⟩

lemma ComparableGerms.of_both {b : X → Y} {c : Y → X} {a : X}
    (hb : Over a b id) (hc : Over (b a) c id)
    (ht : ContinuousAt b a) (h : c ∘ b =ᶠ[𝓝 a] id) :
    ComparableGerms a b id :=
  ⟨hb,(hc.comp ht).congr h EventuallyEq.rfl⟩

lemma over_id {b : X → Y} {a : X} :
    Over a b id ↔ ∃ C α : ℝ≥0, 0 < α ∧ ∃ D ∈ 𝓝 a, HolderOnWith C α b D := by
  constructor
  · rintro ⟨C,α,ha,D,hd,h⟩
    refine ⟨C,α,ha,D,hd,fun y hy z hz => ?_⟩
    -- as FieldRecovery.compact_holder
    rw [edist_dist,edist_dist,ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (h _ hy _ hz)

  · rintro ⟨C,α,ha,D,hd,h⟩
    exact ⟨C,α,ha,D,hd,fun _ hy _ hz => h.dist_le hy hz⟩

lemma over_analytic {f : ℂ → ℂ} {z} (h : AnalyticAt ℂ f z) : Over z f id :=
  let ⟨K,D,hd,lip⟩ := h.contDiffAt.exists_lipschitzOnWith
  over_id.mpr ⟨K,1,zero_lt_one,D,hd,lip.holderOnWith⟩

end

section Chart
variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S]
  {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U]

def Anchored (S : Type) [MetricSpace S] [ChartedSpace ℂ S] : Prop :=
  ∀ t : Tile S, ∀ z ∈ t.source, ComparableGerms z t id

lemma anchored (h : ∀ x : S, ∃ t : Tile S, 0 ∈ t.source ∧ t 0 = x ∧ ComparableGerms 0 t id) :
    Anchored S := by
  intro c z hz
  obtain ⟨t,ht,e,k⟩ := h (c z)
  have cz := c.map_source hz
  have tz : c z ∈ t.target := e ▸ t.map_source ht
  have a := c.analytic_change t hz tz

  let b := t.symm ∘ c
  have eq : b z = 0 := by simp [b,← e,t.left_inv ht]
  rw [← eq] at k
  have eb : t ∘ b =ᶠ[𝓝 z] c :=
    (c.continuousAt hz).eventually (t.eventually_right_inverse tz)
  refine ((k.comp a.continuousAt).trans (g := b) ?_).congr eb EventuallyEq.rfl
  exact ComparableGerms.of_both (over_analytic a)
    (over_analytic (t.analytic_change c (t.map_target tz) (by rwa [eq,e])))
    a.continuousAt ((eb.fun_comp c.symm).trans (c.eventually_left_inverse hz))

variable [IsSurface S] [IsSurface U] {X : Type*} [PseudoMetricSpace X]

lemma Anchored.projected (h : Anchored S)
    {q : U → S} (hq : Hol q) (hq' : IsLocalHomeomorph q) (f : U → X) :
    Hold f ↔ ∀ x, Over x f q := by
  have tile (t : Tile U) {z} (hz : z ∈ t.source) : ComparableGerms z (q ∘ t) id :=
    let ⟨d,e,hd,_⟩ := t.exists_post hq hq' hz
    e ▸ h d z hd
  constructor
  · intro hf x
    obtain ⟨t,hz,rfl⟩ := Tile.exists_center x
    have tx := t.map_source hz
    have g := (over_id.mpr (hf t 0 hz)).trans (tile t hz).2
    rw [←t.left_inv hz] at g
    have e : t ∘ t.symm =ᶠ[𝓝 (t 0)] id := t.eventually_right_inverse tx
    exact (g.comp (t.symm.continuousAt tx)).congr (e.fun_comp f) (e.fun_comp q)
  · exact fun hf t z hz => over_id.mp (((hf _).comp (t.continuousAt hz)).trans (tile t hz).1)

-- Cf. FieldRecovery.DigitRing SurfaceMetric.Tame.hold_iff.
lemma Anchored.holder [CompactSpace S] (h : Anchored S) (f : S → X) :
    Hold f ↔ ∃ C α : ℝ≥0, 0 < α ∧ HolderWith C α f := by
  rw [h.projected contMDiff_id ((Homeomorph.refl S).isLocalHomeomorph)]
  simp_rw [over_id]
  constructor
  · intro g
    simpa only [holderOnWith_univ] using FieldRecovery.compact_holder isCompact_univ (fun x _ => g x)
  · rintro ⟨C,α,ha,g⟩ x
    exact ⟨C,α,ha,univ,univ_mem,g.holderOnWith _⟩

end Chart

lemma hook_over {C α} (hc : 0 ≤ C) (ha : α ∈ Ioo (0:ℝ) 1) {φ : ℂ ≃ₜ ℂ}
    (hφ : Quasisym C α φ) (x : ℂ) :
    Over x φ id :=
  let ⟨K,D,h,g⟩ := hook_germ hc ha hφ x
  ⟨K,⟨α,ha.1.le⟩,NNReal.coe_pos.mp ha.1,D,h,g⟩

section
variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S]

structure ControlledDiskChart (L C α : ℝ) (x : S) where
  e : OpenPartialHomeomorph ℂ S
  source : e.source = Metric.ball 0 1
  upper {z w} : z ∈ e.source → w ∈ e.source → dist (e z) (e w) ≤ L * dist z w
  lower {z w} : z ∈ e.source → w ∈ e.source → dist z w ≤ L * dist (e z) (e w)
  center : e 0 = x
  target {y} : L * dist y x < 1 → y ∈ e.target
  φ : ℂ ≃ₜ ℂ
  zero : φ 0 = 0
  forward : Quasisym C α φ
  inverse : Quasisym C α φ.symm
  t : Tile S
  chart : t.toOpenPartialHomeomorph = flat e φ

variable {L C α : ℝ} {x : S} (F : ControlledDiskChart L C α x)

namespace ControlledDiskChart

lemma tile_apply (z) : F.t z = F.e (F.φ.symm z) := by rw [F.chart]; rfl

lemma tile_source (z) : z ∈ F.t.source ↔ F.φ.symm z ∈ F.e.source := by
  rw [F.chart]; exact and_iff_right (mem_univ _)

lemma symm_zero : F.φ.symm 0 = 0 := F.φ.symm_apply_eq.mpr F.zero.symm

lemma tile_center : F.t 0 = x := by rw [F.tile_apply,F.symm_zero,F.center]

lemma mem : (0:ℂ) ∈ F.e.source := by simp [F.source]

lemma tile_mem : (0:ℂ) ∈ F.t.source := by rw [F.tile_source,F.symm_zero]; exact F.mem

lemma cling (hl : 0 ≤ L) (hc : 0 ≤ C) (ha : α ∈ Ioo (0:ℝ) 1) :
    ComparableGerms 0 F.t id := by
  have k : ComparableGerms (F.φ.symm 0) F.e id := by
    rw [F.symm_zero]
    have hn := F.e.open_source.mem_nhds F.mem
    constructor
    · refine ⟨⟨L,hl⟩,1,zero_lt_one,_,hn, fun _ hy _ hz => ?_⟩
      simpa using! F.upper hy hz
    · refine ⟨⟨L,hl⟩,1,zero_lt_one,_,hn, fun _ hy _ hz => ?_⟩
      simpa using! F.lower hy hz
  rw [show (F.t : ℂ → S) = F.e ∘ F.φ.symm from funext F.tile_apply]
  refine (k.comp F.φ.symm.continuous.continuousAt).trans ?_
  exact ComparableGerms.of_both (hook_over hc ha F.inverse _) (hook_over hc ha F.forward _)
    F.φ.symm.continuous.continuousAt (.of_forall fun _ => F.φ.apply_symm_apply _)

open Metric

lemma lens (hl : 1 ≤ L) (hc : 1 ≤ C) (ha : α ∈ Ioo (0:ℝ) 1)
    {A β} (hA : 1 ≤ A) (haA : 1 ≤ A * α) (hcA : L * C ≤ A)
    (hb : β ∈ Ioc (0:ℝ) 1) (hbC : C * β ^ α ≤ 1) (hbA : L ≤ β * A)
    {h : ℝ} (hp : 0 < h) (hh : C * h < 1) :
    ∃ r, FieldRecovery.Lens A h F.t r := by
  have hl0 := zero_lt_one.trans_le hl
  have hc0 := zero_lt_one.trans_le hc
  have ha0 := ha.1
  have hA0 := zero_lt_one.trans_le hA
  have hb0 := hb.1
  let r := dist (F.φ 0) (F.φ h)
  have hr : 0 < r := dist_pos.mpr (F.φ.injective.ne (by exact_mod_cast hp.ne))
  have dh : dist (0:ℂ) h = h := by simp [abs_of_pos hp]
  have pull {z s} (hs : s ∈ Icc (0:ℝ) 1) (hz : z ∈ closedBall (0:ℂ) (s*r)) :
      dist (F.φ.symm z) 0 ≤ C * s ^ α * h := by
    have g : dist (F.φ 0) z ≤ s*r := by rw [F.zero]; exact mem_closedBall'.mp hz
    have := hook hc0.le ha F.inverse hs g
    rwa [F.φ.symm_apply_apply,F.φ.symm_apply_apply,dh,dist_comm] at this

  have src : closedBall (0:ℂ) r ⊆ F.t.source := by
    intro z hz
    rw [F.tile_source,F.source,mem_ball]
    refine lt_of_le_of_lt ?_ hh
    simpa using pull (s := 1) (z := z) ⟨zero_le_one,le_rfl⟩ (by simpa only [one_mul] using hz)
  refine ⟨r,hA,hp,hr,src,fun s hs hs' y hy => ?_,fun s hs hs' => ?_⟩
  · have t0 : β * s ^ A ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity,(mul_le_of_le_one_left (by positivity) hb.2).trans (Real.rpow_le_one hs.le hs' hA0.le)⟩
    have d : L * dist y x ≤ β * s ^ A * h := by
      rw [F.tile_center,mem_closedBall] at hy
      calc
        _ ≤ β * A * (s ^ A * h / A) := by gcongr
        _ = _ := by field_simp
    have ty := F.target (d.trans_lt ((mul_le_mul_of_nonneg_right (t0.2.trans hc) hp.le).trans_lt hh))
    have e : dist (0:ℂ) (F.e.symm y) ≤ β * s ^ A * dist (0:ℂ) h := by
      rw [dh,dist_comm]
      refine (F.lower (F.e.map_target ty) F.mem).trans ?_
      rwa [F.e.right_inv ty,F.center]
    refine ⟨F.φ (F.e.symm y), ?_, by rw [F.tile_apply,F.φ.symm_apply_apply,F.e.right_inv ty]⟩
    apply mem_closedBall'.mpr
    have := hook hc0.le ha F.forward t0 e
    refine (show dist (0:ℂ) _ ≤ C * (β * s ^ A) ^ α * r from F.zero ▸ this).trans ?_

    apply mul_le_mul_of_nonneg_right _ hr.le
    rw [Real.mul_rpow hb0.le (by positivity),←Real.rpow_mul hs.le,←mul_assoc]
    refine (mul_le_of_le_one_left (by positivity) hbC).trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs hs' haA
  · rintro _ ⟨z,hz,rfl⟩
    have bz := (F.tile_source z).mp (src
      (closedBall_subset_closedBall (mul_le_of_le_one_left hr.le hs') hz))
    rw [mem_closedBall,F.tile_apply,F.tile_apply,F.symm_zero]
    calc
      _ ≤ L * dist (F.φ.symm z) 0 := F.upper bz F.mem
      _ ≤ L * (C * s ^ α * h) := by gcongr; exact pull ⟨hs.le,hs'⟩ hz
      _ = L * C * h * s ^ α := by ring
      _ ≤ _ := by
        have v := Real.rpow_le_rpow_of_exponent_ge hs hs' ((div_le_iff₀' hA0).mpr haA)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hcA hp.le) v (by positivity) (by positivity)

end ControlledDiskChart
end

lemma uniform_ribbon [ReferenceCharts] [EdgeCharts]
    (n : ℕ) {K B : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ {ι S : Type} [Finite ι]
      [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι},
      M.Realizes g p → M.Bounded n → Cloth.Bounded g K → Gauge p dist B →
      Anchored S ∧ FieldRecovery.Round S A h := by
  obtain ⟨J,hj,charts⟩ := ReferenceCharts.charts n
  obtain ⟨C,hc,α,ha,flat⟩ := EdgeCharts.charts K J hK hj.le
  have ha0 := ha.1
  have hc0 := zero_lt_one.trans hc
  have hj0 := zero_lt_one.trans hj
  have hB0 := zero_lt_one.trans_le hB
  let L := J * B
  have hl : 1 ≤ L := one_le_mul_of_one_le_of_one_le hj.le hB
  let β := (1/C) ^ α⁻¹
  have hb : β ∈ Ioc (0:ℝ) 1 :=
    ⟨by dsimp [β]; positivity,Real.rpow_le_one (by positivity) (div_le_self zero_le_one hc.le)
      (by positivity)⟩
  have hbC : C * β ^ α ≤ 1 := by
    rw [← le_div_iff₀' hc0]
    unfold β; rw [←Real.rpow_mul (by positivity),inv_mul_cancel₀ ha0.ne', Real.rpow_one]

  obtain ⟨A,hA,haA,hcA,hbA⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (1/α)).and
    ((eventually_ge_atTop (L*C)).and (eventually_ge_atTop (L/β))))).exists
  refine ⟨A,hA,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hc0)] with h hh
  intro ι S _ _ _ _ M p g hp hm hg hd
  have each (x : S) : Nonempty (ControlledDiskChart L C α x) := by
    obtain ⟨e,he,rfl⟩ := charts hp.toPresents hp.closed hm x
    obtain ⟨φ,hφ⟩ := flat hp hg he.toReference
    refine ⟨e,he.source,fun hz hw => ?_,fun hz hw => ?_,rfl, fun hy => ?_,
      φ,hφ.zero,hφ.forward,hφ.inverse,⟨_,hφ.tile⟩,rfl⟩
    · refine (hd.upper ..).trans ?_
      unfold L; rw [mul_comm J,mul_assoc]
      exact mul_le_mul_of_nonneg_left (he.upper _ hz _ hw) hB0.le
    · refine (he.lower _ hz _ hw).trans ?_
      unfold L; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hd.lower ..) hj0.le
    · apply he.target
      refine (hd.lower ..).trans_lt ?_
      rwa [← one_div, lt_div_iff₀' hj0, ← mul_assoc]

  refine ⟨anchored (fun x => ?_), fun x => ?_⟩
  · obtain ⟨F⟩ := each x
    exact ⟨F.t,F.tile_mem,F.tile_center,F.cling (zero_le_one.trans hl) hc0.le ha⟩
  · obtain ⟨F⟩ := each x
    obtain ⟨r,hr⟩ := F.lens hl hc.le ha hA ((div_le_iff₀ ha0).mp haA)
      hcA hb hbC ((div_le_iff₀' hb.1).mp hbA) hh.1 ((lt_div_iff₀' hc0).mp hh.2)
    exact ⟨F.t,r,F.tile_center,hr⟩

variable {ι S : Type} {M : Mesh ι} {p : ι → ℂ → S} {x y : S}
  {a : Shapes ι} {A : ℝ≥0} {B : ℝ}

lemma Gauge.pos {d} (h : Gauge p d B) : 0 < B := zero_lt_one.trans_le h.one_le

lemma Gauge.right {d} (hd : d = tread p 1) : Gauge p d 1 :=
  ⟨le_rfl, by simp [hd], by simp [hd]⟩

namespace Capped
-- As for tread (port selected lemmas).

lemma nonneg {d} (h : Pace p a x y d) : 0 ≤ d := by
  induction h with
  | refl => exact le_rfl
  | step => exact dist_nonneg
  | trans _ _ h₁ h₂ => exact add_nonneg h₁ h₂

lemma symm {d} (h : Pace p a x y d) : Pace p a y x d := by
  induction h with
  | refl => exact .refl _
  | step i hz hw => rw [dist_comm]; exact .step _ hw hz
  | trans _ _ h₁ h₂ => rw [add_comm]; exact h₂.trans h₁

lemma spec : IsGLB (insert 1 {d | Pace p a x y d}) (capped p a x y) :=
  isGLB_csInf (insert_nonempty ..)
    ((show BddBelow {d | Pace p a x y d} from ⟨0, fun _ => nonneg⟩).insert 1)

lemma le_one (p : ι → ℂ → S) a x y : capped p a x y ≤ 1 := spec.1 (.inl rfl)
lemma le_pace {d} (h : Pace p a x y d) : capped p a x y ≤ d := spec.1 (.inr h)

lemma lo {s} (h : s ≤ 1) (g : ∀ d, Pace p a x y d → s ≤ d) :
    s ≤ capped p a x y :=
  spec.2 (fun _ e => by rcases e with rfl|e; exact h; exact g _ e)

lemma zero_le (p : ι → ℂ → S) a x y : 0 ≤ capped p a x y :=
  lo zero_le_one fun _ => nonneg

lemma gauge (p : ι → ℂ → S) (ha : Aspect a A) : Gauge p (capped p a) A := by
  have hA : 1 ≤ (A:ℝ) := by exact_mod_cast ha.one_le
  have hA0 := zero_lt_one.trans_le hA
  refine ⟨hA,fun x y => (div_le_iff₀' hA0).mp ?_, fun x y => (div_le_iff₀' hA0).mp ?_⟩
  · refine le_tread ((div_le_one hA0).mpr ((le_one ..).trans hA)) fun d t => ?_
    obtain ⟨s,hs,g⟩ := t.pace ha
    exact (div_le_iff₀' hA0).mpr ((le_pace g).trans hs)
  · refine lo ((div_le_one hA0).mpr ((tread_le ..).trans hA)) fun d g => ?_
    obtain ⟨s,hs,t⟩ := g.trail ha
    exact (div_le_iff₀' hA0).mpr ((t.tread_le 1).trans hs)

lemma right (p : ι → ℂ → S) : Aspect (fun _ : ι => 1) 1 ∧ capped p (fun _ => 1) = tread p 1 := by
  have ha : Aspect (fun _ : ι => 1) 1 := ⟨le_rfl,by simp,by simp⟩
  refine ⟨ha,funext₂ fun x y => ?_⟩

  exact le_antisymm (by simpa using (gauge p ha).upper x y)
    (by simpa using (gauge p ha).lower x y)

private lemma topo (m n : MetricSpace S) (K : ℝ≥0)
    (h : ∀ x y, n.dist x y ≤ K * m.dist x y) :
    m.toUniformSpace.toTopologicalSpace ≤ n.toUniformSpace.toTopologicalSpace :=
  continuous_id_iff_le.mp (@LipschitzWith.continuous S S
    m.toPseudoEMetricSpace n.toPseudoEMetricSpace K id
    (@LipschitzWith.of_dist_le_mul S S m.toPseudoMetricSpace n.toPseudoMetricSpace K id h))

variable [Finite ι] [t : TopologicalSpace S] [T2Space S]

lemma compatible (hp : M.Presents p) (ha : Aspect a A) :
    ∃ m : MetricSpace S, m.dist = capped p a ∧ m.toUniformSpace.toTopologicalSpace = t := by
  have g := gauge p ha
  let m : MetricSpace S :=
    { dist := capped p a
      dist_self := fun x => (le_pace (.refl x)).antisymm (zero_le ..)
      dist_comm := fun _ _ => by
        apply le_antisymm <;> exact lo (le_one ..) (fun _ h => le_pace (symm h))
      dist_triangle := fun x y z => by
        rw [← sub_le_iff_le_add]
        refine lo ((sub_le_self _ (zero_le ..)).trans (le_one ..)) fun d hd => ?_
        rw [sub_le_comm]
        refine lo ((sub_le_self _ (nonneg hd)).trans (le_one ..)) fun e he => ?_
        rw [sub_le_iff_le_add,add_comm]
        exact le_pace (hd.trans he)
      eq_of_dist_eq_zero := fun h => hp.tread_sep zero_lt_one (((g.lower _ _).trans (by rw [h,mul_zero]))
        |>.antisymm (tread_nonneg _ zero_le_one ..)) }
  refine ⟨m,rfl,?_⟩

  let n := hp.metric zero_lt_one
  exact le_antisymm (topo m n A g.lower) (topo n m A g.upper)

end Capped

lemma cap_ball {s} (h : s ≤ 1) : capped p a x y < s ↔ ∃ d, Pace p a x y d ∧ d < s := by
  refine ⟨fun lt => ?_, fun ⟨_,g,lt⟩ => (Capped.le_pace g).trans_lt lt⟩
  by_contra! no
  exact lt.not_ge (Capped.lo h no)

open Metric

lemma Gauge.step [MetricSpace S] (h : Gauge p dist B) (i : ι)
    (z) (hz : z ∈ patch) (w) (hw : w ∈ patch) :
    dist (p i z) (p i w) ≤ B * dist z w :=
  (h.upper ..).trans (mul_le_mul_of_nonneg_left (tread_step _ _ _ hz hw) h.pos.le)

section
variable [Finite ι] {X : Type*} [PseudoMetricSpace X]

private lemma raw_lip [TopologicalSpace S] [T2Space S] (hp : M.Presents p)
    {L} {f : S → X} (hf : FaceLip L (fun i => f ∘ p i)) :
    ∃ K : ℝ≥0, ∀ x y, dist (f x) (f y) ≤ K * tread p 1 x y := by
  let := hp.metric zero_lt_one
  have := hp.compact
  obtain ⟨K,h⟩ := (exists_faceLip_iff (p:=p) (f:=f) zero_lt_one rfl).mp ⟨_,hf⟩
  exact ⟨K,h.dist_le_mul⟩

lemma Gauge.lip [MetricSpace S] (h : Gauge p dist B) (hp : M.Presents p) (f : S → X) :
    (∃ L, FaceLip L (fun i => f ∘ p i)) ↔ ∃ L, LipschitzWith L f := by
  constructor
  · rintro ⟨_,hf⟩
    obtain ⟨K,hf⟩ := raw_lip hp hf
    let k : ℝ≥0 := ⟨B, h.pos.le⟩
    refine ⟨K * k, LipschitzWith.of_dist_le_mul fun x y => (hf ..).trans ?_⟩
    rw [NNReal.coe_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lower ..) K.coe_nonneg
  · rintro ⟨L,hf⟩
    have s i : LipschitzOnWith ⟨B,h.pos.le⟩ (p i) patch :=
      LipschitzOnWith.of_dist_le_mul (h.step i)
    exact ⟨_,fun i => hf.comp_lipschitzOnWith (s i)⟩

end

lemma Anchored.chain [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    (h : Anchored S)
    {X : Type*} [PseudoMetricSpace X] (f : S → X) (hd : dist = capped p a) :
    Hold f ↔ ∃ C α : ℝ≥0, 0 < α ∧
      ∀ x y d, Pace p a x y d → dist (f x) (f y) ≤ C * d ^ (α : ℝ) := by
  constructor
  · intro g
    obtain ⟨C,α,ha,hf⟩ := (h.holder f).mp g
    exact ⟨C,α,ha, fun x y _ t => hf.dist_le_of_le (by rw [hd]; exact Capped.le_pace t)⟩
  rintro ⟨C,α,ha,hf⟩
  rw [h.projected contMDiff_id ((Homeomorph.refl S).isLocalHomeomorph)]
  intro x
  refine ⟨C,α,ha,_,ball_mem_nhds x (half_pos zero_lt_one),fun y hy z hz => ?_⟩
  have lt : dist y z < 1 :=
    (dist_triangle y x z).trans_lt (by
      simpa only [add_halves] using add_lt_add (mem_ball.mp hy) (mem_ball'.mp hz))
  change _ ≤ C * dist y z ^ (α:ℝ)
  have c : Continuous (fun d : ℝ => C * d ^ (α : ℝ)) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => .inr α.coe_nonneg))
  refine ge_of_tendsto (c.continuousWithinAt (s := Ioi (dist y z))) ?_
  filter_upwards [Ioc_mem_nhdsGT lt] with s hs

  obtain ⟨d,t,l⟩ := (cap_ball hs.2).mp ((congrFun₂ hd y z).symm.trans_lt hs.1)
  exact (hf y z d t).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Capped.nonneg t) l.le α.coe_nonneg) C.coe_nonneg)

section

variable [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [Finite ι] {g : Cloth ι}

lemma realized_tape [ReferenceCharts] [EdgeCharts] [Twist] (hp : M.Realizes g p)
    (hd : Gauge p dist B) :
    Anchored S ∧ FieldRecovery.Tape S := by
  obtain ⟨K,hK,hg⟩ := Twist.bounded hp.smooth
  obtain ⟨n,hn⟩ : ∃ n, M.Bounded n := ⟨_,M.bounded⟩
  obtain ⟨A,hA,e⟩ := uniform_ribbon n hK hd.one_le
  refine ⟨(e.exists.choose_spec hp hn hg hd).1, ⟨A,hA,e.mono (fun _ t => (t hp hn hg hd).2)⟩,
    FieldRecovery.splint _ p (fun _ => patch) (fun _ => isCompact_patch.isBounded)
      (fun i => ⟨_,hd.step i⟩) hp.surj⟩

lemma realized_harness [ReferenceCharts] [EdgeCharts] [Twist] (hp : M.Realizes g p)
    (hd : Gauge p dist B) :
    Harness p := by
  obtain ⟨h,t⟩ := realized_tape hp hd
  have := hp.toPresents.compact
  refine
    { tape := t
      holder := h.holder
      projected := h.projected
      lip := hd.lip hp.toPresents
      holds := fun f _ hf => ?_
      chain := fun f _ => h.chain f }
  obtain ⟨L,g⟩ := (hd.lip hp.toPresents f).mp ⟨_,hf⟩
  exact (h.holder f).mpr ⟨_,_,zero_lt_one,g.holderWith⟩

end

private structure Test [TopologicalSpace S] [ChartedSpace ℂ S] (d : S → S → ℝ) : Prop where
  model : ∃ (X : Type) (_ : PseudoMetricSpace X) (f : S → X),
    Hold f ∧ ∀ x y, dist (f x) (f y) = d x y
  power {X : Type} [PseudoMetricSpace X] {f : S → X} : Hold f →
    ∃ C α : ℝ≥0, 0 < α ∧ ∀ x y, dist (f x) (f y) ≤ C * d x y ^ (α : ℝ)

private lemma test [MetricSpace S] [ChartedSpace ℂ S]
    (h : ∀ {X : Type} [PseudoMetricSpace X] (f : S → X),
      Hold f ↔ ∃ C α : ℝ≥0, 0 < α ∧ HolderWith C α f) :
    Test (S := S) dist where
  model := ⟨S,_,id,(h _).mpr ⟨_,_,zero_lt_one,LipschitzWith.id.holderWith⟩,fun _ _ => rfl⟩
  power hf :=
    let ⟨C,α,p,g⟩ := (h _).mp hf
    ⟨C,α,p,g.dist_le⟩

private lemma test_mesh [ReferenceCharts] [EdgeCharts] [Twist] [Finite ι]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {g : Cloth ι}
    (hp : M.Realizes g p) :
    Test (tread p 1) :=
  letI := hp.toPresents.metric zero_lt_one
  test (realized_harness hp (.right rfl)).holder

lemma two_measures [ReferenceCharts] [EdgeCharts] [Twist] [Finite ι]
    [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] {g : Cloth ι}
    (hp : M.Realizes g p) (ht : Tame S)
    {d} (hd : Gauge p d B) :
    BiPower d dist := by
  have := hp.toPresents.compact
  have tm := test_mesh hp
  have tt : Test (S := S) dist := test fun _ => ht.hold_iff
  constructor
  · obtain ⟨X,_,f,hf,e⟩ := tm.model
    obtain ⟨C,α,p,g⟩ := tt.power hf
    let k : ℝ≥0 := ⟨B, hd.pos.le⟩
    refine ⟨k * C, α,p, fun x y => (hd.upper _ _).trans ?_⟩
    rw [NNReal.coe_mul,mul_assoc,←e]
    exact mul_le_mul_of_nonneg_left (g ..) hd.pos.le
  · obtain ⟨X,_,f,hf,e⟩ := tt.model
    obtain ⟨C,α,h,g⟩ := tm.power hf
    let k : ℝ≥0 := ⟨B,hd.pos.le⟩
    refine ⟨C * k ^ (α:ℝ), α,h, fun x y => ?_⟩
    have nt := tread_nonneg p zero_le_one x y
    have nd : 0 ≤ d x y := nonneg_of_mul_nonneg_right (nt.trans (hd.lower ..)) hd.pos
    rw [←e, NNReal.coe_mul,NNReal.coe_rpow,mul_assoc,←Real.mul_rpow k.coe_nonneg nd]
    exact (g x y).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow nt (hd.lower ..) α.coe_nonneg) C.coe_nonneg)

theorem DigitBand.of_prerequisites.{u} [ReferenceCharts] [EdgeCharts] [Twist] : DigitBand.{u} where
  two hp ht _ _ hd := two_measures hp ht hd
  round n _ _ hK hB := by
    obtain ⟨A,hA,e⟩ := uniform_ribbon n hK hB
    exact ⟨A,hA,e.mono fun _ g _ _ _ _ _ _ _ _ _ hp hm hg hd => (g hp hm hg hd).2⟩
  harness hp _ := realized_harness hp
  lengths hp _ _ ha :=
    ⟨Capped.gauge _ ha,Capped.compatible hp ha,fun _ _ _ h => cap_ball h⟩
  right := Capped.right

namespace Mesh.Realizes

variable [ReferenceCharts] [EdgeCharts] [Twist] [Finite ι]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  {X : Type*} [PseudoMetricSpace X] {g : Cloth ι}

lemma hold_iff_proj (hp : M.Realizes g p)
    {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
    {q : U → S} (hq : Hol q) (hq' : IsLocalHomeomorph q) {f : U → X} :
    Hold f ↔ ∀ x : U, ∃ C α : ℝ≥0, 0 < α ∧ ∃ D ∈ 𝓝 x, ∀ y ∈ D, ∀ z ∈ D,
      dist (f y) (f z) ≤ C * tread p 1 (q y) (q z) ^ (α : ℝ) :=
  letI := hp.toPresents.metric zero_lt_one
  (realized_harness hp (.right rfl)).projected hq hq' f

lemma hold_of_faceLip (hp : M.Realizes g p)
    {f : S → X} {L} (hf : FaceLip L (fun i => f ∘ p i)) : Hold f :=
  letI := hp.toPresents.metric zero_lt_one
  (realized_harness hp (.right rfl)).holds f hf

end Mesh.Realizes

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
