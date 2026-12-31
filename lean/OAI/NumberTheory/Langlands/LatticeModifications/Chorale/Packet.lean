module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Stencil
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal
import OAI.NumberTheory.Langlands.LatticeModifications.SimplexVolume

/-!
# Product packet aperture

Closed product simplices, their shape and volume.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open Filter Set
open scoped Topology

set_option autoImplicit false

open MeasureTheory Crystal
open scoped Pointwise

variable {S A : Type} [Fintype A] [Fintype S]

private lemma uncurry_volume :
    MeasurePreserving (fun f : S → A → ℝ => Function.uncurry f) := by
  have hm : Measurable (fun f : S → A → ℝ => Function.uncurry f) :=
    Measurable.of_eval fun i => (measurable_pi_apply _).comp (measurable_pi_apply _)
  refine ⟨hm, (Measure.pi_eq (μ := fun _ => volume) fun s hs => ?_).symm⟩
  have e : Function.uncurry ⁻¹' univ.pi s =
      univ.pi (fun j => univ.pi (fun i => s (j,i))) := by
    ext; simp [Set.mem_pi]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), e, Fintype.prod_prod_type]
  simp_rw [volume_pi_pi]

private lemma closed_sum_volume {a : ℝ} (ha : 0 < a) :
    volume {x : A → ℝ | 0 ≤ x ∧ ∑ i, x i ≤ a} =
      ENNReal.ofReal (a ^ Fintype.card A / (Fintype.card A).factorial) := by
  have e {t : ℝ} (ht : 0 < t) : volume (simplex (1 : A → ℝ) t) =
      ENNReal.ofReal (t ^ Fintype.card A / (Fintype.card A).factorial) := by
    rw [volume_simplex (v := 1) (fun _ => one_pos), simplexVol_of_pos _ ht]
    simp
  apply le_antisymm
  · have h : Continuous (fun t : ℝ =>
        ENNReal.ofReal (t ^ Fintype.card A / (Fintype.card A).factorial)) :=
      ENNReal.continuous_ofReal.comp ((continuous_id.pow _).div_const _)
    refine ge_of_tendsto (h.continuousWithinAt (s := Ioi a)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine le_trans (measure_mono fun x hx => ?_) (e (ha.trans ht)).le
    exact ⟨hx.1, by simpa [dotProduct] using lt_of_le_of_lt hx.2 ht⟩
  · refine (e ha).ge.trans (measure_mono fun x hx => ⟨hx.1, ?_⟩)
    simpa [dotProduct] using hx.2.le

namespace Pkt
variable (p : Pkt S A)

lemma size_pos : 0 < p.size := by
  unfold size
  have := p.pos
  positivity

omit [Fintype S] in
lemma coord {x} (h : x ∈ p.pool) (j) : x j - p.v j ≤ p.a := by
  obtain ⟨j,i⟩ := j
  exact le_trans (Finset.single_le_sum (fun i _ => sub_nonneg.mpr (h.1 (j,i))) (Finset.mem_univ i)) (h.2 j)

omit [Fintype S] in
lemma compact : IsCompact p.pool := by
  apply (isCompact_Icc (a := p.v) (b := fun i => p.a + p.v i)).of_isClosed_subset
  · simp only [pool, ofPred_and, ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)
  · exact fun x hx => ⟨hx.1, fun j => sub_le_iff_le_add.mp (p.coord hx j)⟩

lemma meas : MeasurableSet p.pool := p.compact.measurableSet

lemma vol : volume.real p.pool = p.size := by
  let Δ := {x : A → ℝ | 0 ≤ x ∧ ∑ i, x i ≤ p.a}
  let f (x : S → A → ℝ) := p.v + Function.uncurry x
  have mp : MeasurePreserving f := (measurePreserving_add_left volume p.v).comp uncurry_volume
  have pre : f ⁻¹' p.pool = univ.pi fun _ => Δ := by
    ext
    simp [pool, Set.mem_pi, f, Δ, Pi.le_def, forall_and, -Finset.sum_sub_distrib, add_sub_cancel_left]
  rw [← mp.measureReal_preimage p.meas.nullMeasurableSet, pre, Measure.real, volume_pi_pi,
    Finset.prod_const, closed_sum_volume p.pos, ENNReal.toReal_pow, ENNReal.toReal_ofReal]
  · rfl
  · have := p.pos; positivity

lemma vol_pos : 0 < volume.real p.pool := p.vol.symm ▸ p.size_pos

variable (S A)

def shape : Pkt S A := ⟨0, le_rfl, 1, one_pos⟩

omit [Fintype S] in
lemma shape_pool : (shape S A).pool =
    {x | 0 ≤ x ∧ ∀ j, ∑ i, x (j,i) ≤ 1} := by simp [shape, pool]

def aperture : Aperture (S × A) where
  q := (shape S A).pool
  compact := (shape S A).compact
  vol_pos := (shape S A).vol_pos
  zero_mem := by simp [shape_pool]
  convex := by
    rw [shape_pool]
    intro x hx y hy a b ha hb he
    refine ⟨add_nonneg (smul_nonneg ha hx.1) (smul_nonneg hb hy.1), fun j => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx.2 j) ha)
      (mul_le_mul_of_nonneg_left (hy.2 j) hb)).trans (by simp [he])

variable {S A}

lemma aperture_packet : (aperture S A).packet p.v p.a = p.pool := by
  change {p.v} + p.a • (shape S A).pool = p.pool
  rw [shape_pool]
  apply Subset.antisymm
  · rintro _ ⟨_, rfl, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨le_add_of_nonneg_right (smul_nonneg p.pos.le hx.1), fun j => ?_⟩
    simp only [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    simpa using mul_le_mul_of_nonneg_left (hx.2 j) p.pos.le
  · intro x hx
    refine ⟨p.v, rfl, x - p.v, ⟨p.a⁻¹ • (x - p.v), ?_, smul_inv_smul₀ p.pos.ne' _⟩,
      add_sub_cancel ..⟩
    refine ⟨smul_nonneg (inv_nonneg.mpr p.pos.le) (sub_nonneg.mpr hx.1), fun j => ?_⟩
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum]
    exact (inv_mul_le_one₀ p.pos).mpr (hx.2 j)

def plus (q : Pkt S A) : Pkt S A :=
  ⟨p.v + q.v, add_nonneg p.nonneg q.nonneg, p.a + q.a, add_pos p.pos q.pos⟩

lemma plus_subset (q : Pkt S A) {z L M}
    (hp : p.pool ⊆ simplex z L) (hq : q.pool ⊆ simplex z M) :
    (p.plus q).pool ⊆ simplex z (L+M) := by
  rw [← aperture_packet] at hp hq ⊢
  change (aperture S A).packet (p.v + q.v) (p.a + q.a) ⊆ _
  rintro _ ⟨_, rfl, _, ⟨x, hx, rfl⟩, rfl⟩
  beta_reduce
  rw [add_smul, add_add_add_comm]
  have h1 : p.v + p.a • x ∈ simplex z L := hp ⟨_, rfl, _, ⟨x, hx, rfl⟩, rfl⟩
  have h2 : q.v + q.a • x ∈ simplex z M := hq ⟨_, rfl, _, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨add_nonneg h1.1 h2.1, by rw [dotProduct_add]; exact add_lt_add h1.2 h2.2⟩

def growth (q : Pkt S A) :=
  (1 + q.a / p.a) ^ (Fintype.card A * Fintype.card S)

lemma plus_size (q : Pkt S A) : (p.plus q).size = p.size * p.growth q := by
  have e : (p.plus q).a = p.a * (1 + q.a / p.a) := by
    simp [plus, mul_add, mul_div_cancel₀ _ p.pos.ne']
  simp only [size, growth, e, pow_mul, ← mul_pow]
  rw [mul_pow (n := Fintype.card A), mul_div_right_comm]

lemma growth_bounds (q : Pkt S A) {d : ℝ} (h : q.a ≤ d * p.a) :
    1 ≤ p.growth q ∧ p.growth q ≤ (1+d) ^ (Fintype.card A * Fintype.card S) := by
  have h1 : 1 ≤ 1 + q.a / p.a := le_add_of_nonneg_right (div_nonneg q.pos.le p.pos.le)
  exact ⟨one_le_pow₀ h1, pow_le_pow_left₀ (zero_le_one.trans h1)
    (by simpa using (div_le_iff₀ p.pos).mpr h) _⟩

lemma of_packet {u a z B} (ha : 0 < a) (h : (aperture S A).packet u a ⊆ simplex z B) :
    ∃ q : Pkt S A, u = q.v ∧ a = q.a :=
  have hx : u + a • 0 ∈ simplex z B :=
    h ⟨u, rfl, _, ⟨0, (aperture S A).zero_mem, rfl⟩, rfl⟩
  ⟨⟨u, by simpa using hx.1, a, ha⟩, rfl, rfl⟩

lemma exists_subset (z : S × A → ℝ) {B} (hb : 0 < B) :
    ∃ p : Pkt S A, p.pool ⊆ simplex z B := by
  have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun a : ℝ => (∑ i, |z i|) * a) (𝓝[>] 0) (𝓝 0) :=
    by simpa using h0.const_mul (∑ i, |z i|)
  obtain ⟨a, ha, hx⟩ :=
    ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds hb))).exists
  let p : Pkt S A := ⟨0, le_rfl, a, ha⟩
  refine ⟨p, fun x h => ⟨h.1, lt_of_le_of_lt ?_ hx⟩⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul (le_abs_self _) (by simpa [p] using p.coord h i)
    (h.1 i) (abs_nonneg _)

end Pkt

end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
