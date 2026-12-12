module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatGapVariation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatCompactRestrictions

/-!
# Local Euler records and pair comparison
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

open scoped Laplacian
universe u
section
variable {X : Type*} [MetricSpace X]

structure Coat (B : Form X) (U K : Set ℂ) (w : ℂ → ℝ) (τ : ℝ)
    (a f : ℂ → X) (e : ℝ) : Prop where
  lip : LocallyLipschitzOn U f
  opt (g : ℂ → X) (hg : LocallyLipschitzOn U g) (he : EqOn g f (U \ K)) :
    reading K (apart a f) w ≤
      reading K (apart a g) w + 2 * τ * FieldRecovery.diff B K f g + e

/-- Local record of an implicit Euler step. -/
@[expose]
def LocalEulerLimit [WSpace X] [Space X] (U K : Set ℂ) (w : ℂ → ℝ) (τ : ℝ)
    (a f : ℂ → X) : Prop :=
  TiltedLaw K a ∧ ∃ (B : Form X) (F : ℕ → ℂ → X) (e : ℕ → ℝ),
    B.Valid ∧ Lifted K atTop F f ∧ Tendsto e atTop (𝓝 0) ∧ ∀ n, Coat B U K w τ a (F n) (e n)

lemma LocalEulerLimit.fog [WSpace X] [Space X] {U K} {w τ} {a f : ℂ → X}
    (h : LocalEulerLimit U K w τ a f) : TiltedLaw K f := by
  obtain ⟨_,_,_,_,_,hf,_⟩ := h
  exact hf.base

end

section

structure Reads (K : Set ℂ) (f : ℂ → ℝ) (x : ℝ) : Prop where
  int : IntegrableOn f K
  eq : (∫ z in K, f z) = x

variable {K : Set ℂ} {f g : ℂ → ℝ} {x y : ℝ}

lemma reads (hk : IsCompact K) (hf : IntegrableOn f K) (hg : ContinuousOn g K) :
    Reads K (fun z => f z * g z) (reading K f g) :=
  ⟨ride hk hf hg,rfl⟩

lemma Reads.add (h : Reads K f x) (k : Reads K g y) :
    Reads K (fun z => f z + g z) (x+y) :=
  ⟨h.int.integrable.add k.int,by rw [integral_add h.int k.int,h.eq,k.eq]⟩

lemma Reads.sub (h : Reads K f x) (k : Reads K g y) :
    Reads K (fun z => f z - g z) (x-y) :=
  ⟨h.int.integrable.sub k.int,by rw [integral_sub h.int k.int,h.eq,k.eq]⟩

lemma Reads.mul (c : ℝ) (h : Reads K f x) : Reads K (fun z => c * f z) (c*x) :=
  ⟨h.int.integrable.const_mul _,by rw [integral_const_mul,h.eq]⟩

lemma Reads.le (hk : MeasurableSet K) (h : Reads K f x) (k : Reads K g y)
    (le : ∀ z ∈ K, f z ≤ g z) : x ≤ y :=
  h.eq.symm.trans_le ((setIntegral_mono_on h.int k.int hk le).trans_eq k.eq)

lemma Reads.congr (hk : MeasurableSet K) (h : Reads K f x) (k : Reads K g y)
    (he : EqOn f g K) : x = y :=
  h.eq.symm.trans ((setIntegral_congr_fun hk he).trans k.eq)

end

namespace Coat
variable {U K : Set ℂ} {w r : ℂ → ℝ} {τ : ℝ}

def tax (w r : ℂ → ℝ) (τ : ℝ) (z : ℂ) :=
  (1 - 2 * r z) * (r z * w z - τ * Δ r z)

lemma cont_stepWeight (hw : ContinuousOn w K) (hr : Torch K r) :
    ContinuousOn (tax w r τ) K :=
  (EmbeddingLaw.coef hr).continuous.continuousOn.mul
    ((hr.cont.continuousOn.mul hw).sub
      (continuousOn_const.mul hr.lap_cont.continuousOn))

lemma price_point {X : Type*} [MetricSpace X] [Space X]
    (a b x y : X) (w : ℝ) (hw : 0 ≤ w) (t : I) (L τ : ℝ) :
    dist a (chord x y t) ^ 2 * w + dist b (chord y x t) ^ 2 * w +
      τ * (dist x y ^ 2 * ((1 - 2 * (t : ℝ)) * L)) +
      dist x y ^ 2 * ((1 - 2 * (t : ℝ)) * ((t : ℝ) * w - τ * L)) ≤
    dist a x ^ 2 * w + dist b y ^ 2 * w + dist a b ^ 2 * ((t : ℝ) * w) := by
  have ht := unitInterval.nonneg t
  have hc := cross_le a b x y
  unfold cross at hc
  have hd := cn y x t b
  rw [dist_comm y x] at hd
  linear_combination w * cn x y t a + w * hd + 2 * w * (t : ℝ) * hc +
    w * (t : ℝ) * sq_nonneg (dist a b - dist x y)

variable
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [PureSpace X]
  [WeakCalculus.Scalar] [Rope.{u}] [FieldRecovery.PairedData.{u}]
  (alg : MetricVelocity.Foundations.{0,0})
  (hm : Mat U K) (hw : ContinuousOn w K) (hp : ∀ z ∈ K, 0 < w z)
  (ht : 0 < τ) {f g a b : ℂ → X}

include alg hm hw hp ht

lemma pair (hr : Torch K r) (hle : ∀ z, r z ≤ 1)
    {B C : Form X} (hB : B.Valid) (hC : C.Valid)
    (ha : TiltedLaw K a) (hb : TiltedLaw K b)
    {e e'} (hf : Coat B U K w τ a f e) (hg : Coat C U K w τ b g e') :
    reading K (apart f g) (tax w r τ) ≤ reading K (apart a b) (r * w) + e + e' := by
  have : Nonempty X := ⟨f 0⟩
  let t (z) : I := ⟨r z,hr.nonneg z,hle z⟩
  have hl : LocallyLipschitzOn U t := by
    exact show LocallyLipschitzOn U r from
      (hr.diff.of_le (by decide)).locallyLipschitz.locallyLipschitzOn
  have hz (z) (h : z ∈ U \ K) : t z = 0 := Subtype.ext (hr.out h.2)
  have x := Rope.join hf.lip hg.lip hl hm.op
  have y := Rope.join hg.lip hf.lip hl hm.op
  have j := hf.opt _ x (fun z h => by simp [FieldRecovery.meet, hz z h])
  have k := hg.opt _ y (fun z h => by simp [FieldRecovery.meet, hz z h])
  have p := (FieldRecovery.PairedData.chart hm.op hm.cp hm.sub).pair hB hC hf.lip hg.lip hl hz
  have q : energy 1 (FieldRecovery.signed f g t) K - energy 1 (FieldRecovery.gap f g) K ≤
      reading K (apart f g) ((1 - 2 * r) * Δ r) :=
    EmbeddingLaw.release alg hm (gap_loc hf.lip hg.lip) hr hle
  have fg {k : ℂ → X} (hl : LocallyLipschitzOn U k) : TiltedLaw K k :=
    fog hm.cp (hl.continuousOn.mono hm.sub)
  have ff := fg hf.lip
  have gg := fg hg.lip
  have inq := Reads.le hm.cp.measurableSet
    ((((reads hm.cp (ha.pair (fg x)) hw).add (reads hm.cp (hb.pair (fg y)) hw)).add
        ((reads hm.cp (ff.pair gg)
          (((EmbeddingLaw.coef hr).continuous.mul hr.lap_cont).continuousOn)).mul τ)).add
      (reads hm.cp (ff.pair gg) (cont_stepWeight (τ := τ) hw hr)))
    (((reads hm.cp (ha.pair ff) hw).add (reads hm.cp (hb.pair gg) hw)).add
      (reads hm.cp (ha.pair hb) (hr.cont.continuousOn.mul hw)))
    (fun z hz => price_point (a z) (b z) (f z) (g z) (w z) (hp z hz).le (t z) (Δ r z) τ)
  linear_combination inq + j + k + 2 * τ * p + τ * q

lemma pass (hac : LocalEulerLimit U K w τ a f) (hbc : LocalEulerLimit U K w τ b g)
    (hr : Torch K r) (hle : ∀ z, r z ≤ 1) :
    reading K (apart f g) (tax w r τ) ≤ reading K (apart a b) (r * w) := by
  obtain ⟨ha,B,F,e,hB,lf,le,hf⟩ := hac
  obtain ⟨hb,C,G,d,hC,lg,ld,hg⟩ := hbc
  simpa using le_of_tendsto_of_tendsto'
    ((lf.pair lg).test hm.cp (cont_stepWeight hw hr))
    ((tendsto_const_nhds.add le).add ld)
    (fun i => pair alg hm hw hp ht hr hle hB hC ha hb (hf i) (hg i))

lemma compare (ha : LocalEulerLimit U K w τ a f) (hb : LocalEulerLimit U K w τ b g) (hr : Torch K r) :
    reading K (apart f g) (r * w) ≤
      reading K (apart a b) (r * w) + τ * reading K (apart f g) (Δ r) := by
  have ri := hr.cont.continuousOn.mul hw
  have fg := ha.fog.pair hb.fog
  have R := reads hm.cp fg ri
  have L := reads hm.cp fg hr.lap_cont.continuousOn
  have c : ContinuousOn (r * (r * w - τ • Δ r)) K :=
    hr.cont.continuousOn.mul (ri.sub (continuousOn_const.smul hr.lap_cont.continuousOn))
  have C := reads hm.cp fg c
  have A := reads hm.cp (ha.1.pair hb.1) ri
  let b0 := reading K (apart a b) (r * w) + τ * reading K (apart f g) (Δ r)
  let b1 := reading K (apart f g) (r * (r * w - τ • Δ r))
  have tend : Tendsto (fun x : ℝ => b0 + x * (2 * b1)) (𝓝[>] 0) (𝓝 b0) := by
    simpa using tendsto_const_nhds (x := b0) |>.add
      ((show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (2 * b1))
  apply ge_of_tendsto tend
  filter_upwards [hr.shrink hm.cp, self_mem_nhdsWithin] with x hx hx0
  change 0 < x at hx0
  apply le_of_mul_le_mul_left _ hx0
  have hs := hr.smul hx0.le
  have h := pass alg hm hw hp ht ha hb hs hx
  rw [Reads.congr hm.cp.measurableSet
    (reads hm.cp fg (cont_stepWeight hw hs)) (((R.sub (L.mul τ)).sub (C.mul (2*x))).mul x) ?_,
    Reads.congr hm.cp.measurableSet
      (reads hm.cp (ha.1.pair hb.1) (hs.cont.continuousOn.mul hw)) (A.mul x) ?_] at h
  · dsimp only [b0, b1]
    linear_combination h
  · intro z _
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro z _
    simp only [tax, InnerProductSpace.laplacian_smul x hr.diff.contDiffAt,
      Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

end Coat
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
