module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayCertificateOps
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.HullOps

/-!
# Two-level arrays

Our use: inner array over branches, outer over sample indices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice Presentation Batch Filter Topology
open scoped BigOperators

variable {ι : Type} {U : Ultrafilter ι} {I J : Reg ι} {X Y Z : Type*}

/-- Compose two array relations. -/
def Cascade (R : (Index J → X) → Y → Prop) (S : (Index I → Y) → Z → Prop)
    (f : Index I → Index J → X) (z : Z) : Prop :=
  ∃ g, (∀ i, R (f i) (g i)) ∧ S g z

lemma nested_mean (f : ∀ i, I i → J i → ℝ) (a : Index I → Index J → ℝ)
    (lim : ∀ k j, Tendsto (fun i => f i (k i) (j i)) U (𝓝 (a k j))) :
    ∃ b : ℝ, Cascade (Mean U J) (Mean U I) a b ∧
      Tendsto (fun i => 𝔼 k, 𝔼 j, f i k j) U (𝓝 b) := by
  choose c hc using fun k => tendsto_average_exists _ (lim k)
  let v (i) (k : I i) := (∑ t, f i k t) / J.dim i
  obtain ⟨b,hb⟩ := tendsto_average_exists v hc
  refine ⟨b, ⟨c, fun k => ⟨_, lim k, hc k⟩, ⟨v, hc, hb⟩⟩, ?_⟩
  simpa [Frame.dim, Finset.expect_eq_sum_div_card]

variable [MetricSpace X] [Lattice X] [Book X] [Priced X]
  [MetricSpace Y] [Lattice Y] [Book Y] [Priced Y]
  [MetricSpace Z] [Lattice Z] [Book Z] [Priced Z]
  {R : (Index J → X) → Y → Prop} {S : (Index I → Y) → Z → Prop}

-- Same proof as OAI.NumberTheory.Transcendence.Schanuel.Presentation.Batch.Transfer, Tabulates.dist_sq_le
private lemma strict_le (h : Packed U R) {x x' : Index J → X} {y y' : Y}
    (hy : R x y) (hy' : R x' y')
    {a : Index J → ℝ} {b : ℝ} (hm : Mean U J a b)
    (g : ∀ j, dist (x j) (x' j) ^ 2 ≤ a j) :
    dist y y' ^ 2 ≤ b := by
  rw [Priced.dist_sq, ← le_inv_mul_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply Mean.integral_le (F := fun j t => call (x j) (x' j) t + call (x' j) (x j) t)
    (hx := hm.mul 2⁻¹)
  · exact fun t => (h.calls hy hy' t).add (h.calls hy' hy t)
  · exact fun _ => (call_anti ..).add (call_anti ..)
  · exact fun _ _ => add_nonneg (call_nonneg ..) (call_nonneg ..)
  · exact fun _ => (integrable_call ..).add (integrable_call ..)
  · exact (integrable_call ..).add (integrable_call ..)
  · intro j
    rw [le_inv_mul_iff₀ (by norm_num : (0:ℝ) < 2), ← Priced.dist_sq]
    exact g j

private lemma young {M : Type*} [MetricSpace M] {a b c d : M} {ε q : ℝ}
    (he : 0 < ε) (he1 : ε ≤ 1)
    (ha : dist a b ≤ ε) (hd : dist d c ≤ ε)
    (hq : dist b c ^ 2 ≤ q) :
    dist a d ^ 2 ≤ (1+ε)*q + 8*ε := by
  have : dist a d ≤ dist b c + 2*ε := by
    linarith only [ha, hd, dist_comm d c, dist_triangle4 a b c d]
  refine (pow_le_pow_left₀ dist_nonneg this 2).trans ?_
  nlinarith only [mul_nonneg he.le (sq_nonneg (dist b c - 2)),
    mul_nonneg he.le (sub_nonneg.mpr hq), hq, he1, he.le]

lemma Packed.sq_le (h : Packed U R) {x x' : Index J → X} {y y' : Y}
    (hy : Hull R x y) (hy' : Hull R x' y')
    {a : Index J → ℝ} {b : ℝ} (hm : Mean U J a b)
    (g : ∀ j, dist (x j) (x' j) ^ 2 ≤ a j) :
    dist y y' ^ 2 ≤ b := by
  let f ε := (1+ε)*((1+ε)*b + 8*ε) + 8*ε
  rw [show b = f 0 by simp [f]]
  apply ge_of_tendsto (b := dist y y' ^ 2)
    (((show Continuous f by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds :
      Tendsto f (𝓝[>] 0) _)
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with ε he
  obtain ⟨_,_,hu,dx,dy⟩ := hy _ he.1
  obtain ⟨_,_,hu',dx',dy'⟩ := hy' _ he.1
  refine young he.1 he.2 dy dy'
    (strict_le h hu hu' ((hm.mul _).add (.const _)) fun j => ?_)
  exact young he.1 he.2 ((dist_comm ..).trans_le (dx j)) ((dist_comm ..).trans_le (dx' j)) (g j)

lemma Cascade.sq_le (h : Packed U R) (k : Packed U S)
    {f g : Index I → Index J → X} {x y : Z}
    (hf : Cascade (Hull R) (Hull S) f x)
    (hg : Cascade (Hull R) (Hull S) g y)
    {a b} (hm : Cascade (Mean U J) (Mean U I) a b)
    (p : ∀ i j, dist (f i j) (g i j) ^ 2 ≤ a i j) :
    dist x y ^ 2 ≤ b := by
  obtain ⟨_, hf, hf'⟩ := hf
  obtain ⟨_, hg, hg'⟩ := hg
  obtain ⟨_, ha, hb⟩ := hm
  exact k.sq_le hf' hg' hb fun i => h.sq_le (hf i) (hg i) (ha i) (p i)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
