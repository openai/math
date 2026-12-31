module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.SensorCross
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sync
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.CorrTurn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermExactAPI

/-!
# Uniform listening to a pair of cover cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith Set Filter TimeGroup Topology
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}
variable {C : B.R.N}

/-- A paid pair of cover cuts giving a seed with adjustable center and boost. -/
structure Dial (B : Base) [B.R.NeutralTensor]
    (D : B.R.wires.SubRightAct (TimeGroup G)) (C : B.R.N) where
  X : NC C
  Y : NC C
  hx : Member D C X
  hy : Member D C Y
  rx : (B.R.ofN C).Rational X
  ry : (B.R.ofN C).Rational Y

namespace Dial

variable (p : Dial B D C)

abbrev tm (x : Multiplicative ℝ) : TimeGroup G := (x,1)

def seed (x u : Multiplicative ℝ) : ProbeSeed D C :=
  ⟨turn D C (tm (u*x)) p.X, turn D C (tm u) p.Y, p.hy.move _⟩

def signal (z : TimeGroup G) := rk (p.X ⊓ turn D C z p.Y)

def bar (k : G) := p.signal (1,k)

omit [TopologicalSpace G] [MeasurableSpace G] in
theorem beat (x u : Multiplicative ℝ) (z : TimeGroup G) :
    rk ((p.seed x u).X ⊓ turn D C (tm u * z) p.Y) = p.signal (z.1/x,z.2) := by
  have eq : tm u * z = (z.1/x,z.2) * tm (u*x) := by
    apply Prod.ext
    · change u*z.1 = z.1/x*(u*x)
      rw [mul_left_comm (z.1/x) u, div_mul_cancel]
    · simp [tm]
  rw [eq, turn_mul]
  unfold seed signal
  dsimp only
  rw [← p.hx.turn_inf (p.hy.move _), (p.hx.inf (p.hy.move _)).rk_turn]

theorem inf_lip {α : Type*} [Lattice α] [Ranked α] (x y u v : α) :
    |rk (x ⊓ y) - rk (u ⊓ v)| ≤ rdist x u + rdist y v :=
  (abs_rk_sub_le_rdist ..).trans ((le_add_of_nonneg_left (rdist_nonneg ..)).trans
    (rdist_sup_add_rdist_inf x y u v))

omit [MeasurableSpace G] in
theorem near (hc : D.IsContinuous) {ε : ℝ} (he : 0 < ε) :
    ∃ η > 0, ∀ r : Multiplicative ℝ, |r.toAdd| < η →
      ∀ k : G, |p.signal (r,k) - p.bar k| ≤ ε := by
  have h : Continuous (fun t : ℝ => turn D C (tm (Multiplicative.ofAdd t)) p.Y) :=
    (continuous_turn hc).comp (continuous_id.prodMk continuous_const)
  obtain ⟨η,hp,sm⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := 0)) ε he
  refine ⟨η,hp,fun r hr k => (inf_lip p.X _ p.X _).trans ?_⟩
  rw [rdist_self, zero_add, ← dist_eq_rdist]
  have h' := p.hy.inv_dist (tm r) (tm 1) (1,k)
  simp only [tm, Prod.mk_mul_mk, mul_one, one_mul] at h'
  rw [h']
  exact (sm (x := r.toAdd) (by rwa [Real.dist_eq,sub_zero])).le

variable {v : Sight B.P D} [GermExactAPI]

theorem hears (hd : IsCover B D) (sync : Sync D v.γ v.θ) {ε : ℝ} (he : 0 < ε) :
    ∃ c > 0, ∃ η > 0, ∀ x u : Multiplicative ℝ, ∀ z : TimeGroup G, |z.1.toAdd - x.toAdd| < η →
      ∀ t, 0 < t → t ≤ c * scale (tm u * z) →
        |v.echoLen z (p.seed x u) t - t * p.bar z.2| ≤ t * ε := by
  obtain ⟨c,hc,sm⟩ := sync.sync C p.Y p.hy _ (half_pos he)
  obtain ⟨η,hp,near⟩ := p.near v.continuous (half_pos he)
  refine ⟨c,hc,η,hp,fun x u z hz t ht le => ?_⟩
  have eq : v.drive z (p.seed x u) =
      fun n => turn D C (tm u * z * v.θ⁻¹ * tauBack n) p.Y := by
    funext n
    rw [mul_assoc (tm u) z _, mul_assoc (tm u), turn_mul]
    rfl
  have h := sm _ _ ht le
  rw [← eq, dist_comm] at h
  let b := v.γ.bar (B.R.ofN C) t (fun _ => (p.seed x u).X)
  have k := inf_lip b (v.γ.bar _ t (v.drive z (p.seed x u))) b
    (v.γ.bar _ t (fun _ => turn D C (tm u * z) p.Y))
  have hx : (B.R.ofN C).Visible (p.seed x u).X := (p.hx.rat hd p.rx _).visible
  have hy := (p.hy.rat hd p.ry (tm u * z)).visible
  unfold b at k
  rw [rdist_self, zero_add, ← dist_eq_rdist, ← v.good.bar_inf t hx hy,
    v.good.rk_bar_const, max_eq_left ht.le, p.beat] at k
  refine (abs_sub_le _ (t * p.signal (z.1/x,z.2)) _).trans ?_
  rw [← show t*(ε/2)+t*(ε/2)=t*ε by ring]
  apply add_le_add (k.trans h)
  rw [← mul_sub, abs_mul, abs_of_pos ht]
  exact mul_le_mul_of_nonneg_left (near _ hz _) ht.le

end Dial
end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
