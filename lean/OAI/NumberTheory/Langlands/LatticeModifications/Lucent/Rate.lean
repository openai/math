module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Costs

/-!
Depth and fee rescaling for stage charts and prices.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open Crystal

section
variable {α : Type*} [Lattice α] [Ranked α] [OrderBot α] [Lowers α]
  {ι F : Type} [Preorder F] [Zero F] {δ : F → ℝ} {D : Chart ι F α}
  {K : Set (ι → ℝ)} {r c : ℝ}

lemma depth_tidy (k : Region K) (q : Tidy K δ D) (hr : 0 < r) :
    Tidy K δ (fun s z => D s (r • z)) where
  outline s := {
    zero hz := (q.outline s).zero (k.radial hr hz)
    lowerD hz := (q.outline s).lowerD (k.radial hr hz)
    anti hz hz' le := (q.outline s).anti (k.radial hr hz) (k.radial hr hz')
      (smul_le_smul_of_nonneg_left le hr.le)
    gate x := by
      constructor
      · intro z b t hz ht ht' h
        rw [smul_comm]
        exact ((q.outline s).gate _).radial (k.radial hr hz) ht ht' h
      · intro z z' u v a b hz hz' hu hv ha hb he
        rw [smul_add, smul_comm r a, smul_comm r b]
        exact ((q.outline s).gate _).chord (k.radial hr hz) (k.radial hr hz') hu hv ha hb he
  }
  anti hz := q.anti (k.radial hr hz)
  scale hz := q.scale (k.radial hr hz)

lemma depth_cap [Fintype ι] (k : Region K) {D : (ι → ℝ) → ℝ → α}
    (q : SoftCap K D c) (hr : 0 < r) :
    SoftCap K (fun z => D (r • z)) (c / r ^ Fintype.card ι) := by
  intro z hz h
  have e := vol_scale z h hr one_pos
  rw [one_mul, one_div, inv_pow] at e
  rw [div_eq_mul_inv, mul_assoc, ← e]
  exact q _ (k.radial hr hz) h
end

section
variable {ι : Type} [Fintype ι] {z : ι → ℝ} {g r mag base a w t : ℝ} {K : Set (ι → ℝ)}

lemma depth_ball {y} (h : y ∈ Metric.closedBall z g) (hr : 0 < r) :
    r • y ∈ Metric.closedBall (r • z) (r*g) := by
  rw [Metric.mem_closedBall, dist_smul₀, Real.norm_of_nonneg hr.le]
  exact mul_le_mul_of_nonneg_left h hr.le

lemma depth_zone (k : GoodCone K) (h : CardZone mag K z g) (hr : 0 < r) :
    CardZone mag K (r • z) (r*g) := by
  refine ⟨mul_pos hr h.1, fun y hy => ?_⟩
  have t := depth_ball hy (inv_pos.mpr hr)
  rw [inv_smul_smul₀ hr.ne', mul_left_comm mag, inv_mul_cancel_left₀ hr.ne'] at t
  simpa only [smul_inv_smul₀ hr.ne'] using k.smul_mem hr (h.2 t)
end

universe u
variable
  {I : Type u} {U : UFrame I} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [Serre.Available.{u}]
  {ι F : Type} [Fintype ι] [Zero F] [Preorder F]
  {K : Set (ι → ℝ)} {δ : F → ℝ} {X : Aerial C}
  {D : Chart ι F (X.Pic v)} {c mag base r : ℝ}

lemma depth_admits (k : GoodCone K) (q : Admits v K δ X D c mag base) (hr : 0 < r) :
    Admits v K δ X (fun s z => D s (r • z)) (c / r ^ Fintype.card ι) mag (base/r) where
  nonneg := div_nonneg q.nonneg (pow_pos hr _).le
  tidy := depth_tidy (region_wing k) q.tidy hr
  soft := depth_cap (region k) q.soft hr
  adds := by
    intro z g zone i a ha w hw
    have fee : a/r * base < w := by rwa [div_mul_eq_mul_div, mul_div_assoc]
    obtain ⟨Y, E, t, p, zero, pay⟩ := q.adds (depth_zone k zone hr) i _ (div_pos ha hr) w fee
    refine ⟨Y, fun s y => E s (r • y), depth_tidy (region_wing k) t hr, depth_cap (region k) p hr,
      fun s y hy => zero s _ (fun j => k.smul_mem hr (hy j)), ?_⟩
    intro τ _ s y hy b u t
    have e (j) : a/r * (r • y j) i = a * y j i := by
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hr.ne']
    simpa only [e] using pay s _ (fun j => depth_ball (hy j) hr) b u t

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
