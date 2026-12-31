module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Runner
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Matching.Badge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Drop

/-!
# Calibration counts
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

variable {w w' : Ctx Noise} {V : Voice D} {g : Gallery D}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]

open scoped Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Matching Ranked Filter Topology
variable {ι : Type}

namespace Arc
variable (D)

def success (p : Matching w) (X : M.Sq w.pos) :=
  D.B.scale ^ Fintype.card w.pos * p.yield M X

/-- Two rank measurements for displayed matches. -/
structure Herald : Prop where
  base {n : Machine D.P} (h : D.Green n)
    {w : Ctx Noise} (p : Matching w) (f : w.pos ↪ n.A.pos) {X} :
    (D.L.cov n).submatrix f f = X → M.PD (p.one M X) →
    rk (D.B.patch (m := n) D.S p f) = D.S.total n * D.success p X
  probe {n : Machine D.P} (h : D.Green n) (x : Plug D.P n.A)
    {w : Ctx Noise} (p : Matching w) (f : w.pos ↪ n.A.pos) (y : M.Probe w.pos) {t : ℝ} {X} :
    (D.L.cov n).submatrix f f = X → M.PD (p.one M X) →
    (D.L.cov n * D.L.query x).submatrix f id = M.col y →
    D.L.spread x.stamp = false →
    1 + M.a * D.L.charge x.stamp - M.rent (M.var (D.L.cov n) (D.L.query x)) = t →
    rk (D.B.patch (m := n.take (.leaf x)) D.S p f) = D.S.total n * D.success p X *
      max (t + M.eval (p.price M X) (M.square y)) 0

variable [MatrixVolume.IntegralityTheorem]
include D in
lemma a_eq : M.a = M.mass := by
  obtain ⟨k,h⟩ := MatrixVolume.IntegralityTheorem.result D.meter.laws 1 (one_mem _) (star_one _) (one_mul _)
  rw [MatrixVolume.theta_one M.n_pos,mul_one] at h
  rw [ModeAlg.mass,h,Nat.floor_natCast]

lemma herald [MatrixVolume.MixedTheorem] [MatrixVolume.RepetitionTheorem] :
    D.Herald where
  base {_} h {_} p f {_} eq pd := by
    rw [Badge.patch, D.jewel.gems _ _ _ D.badge h p.swap_swap,
      Meter.gems, ← p.badgeBottom_of M _ eq]
    rw [mul_assoc,success]
    exact congrArg (fun z => _ * (_ * z)) (pollen_badgeBottom D.meter.laws D.a_eq pd)
  probe {n} h x {w} p f y {t X} eq pd col hx ht := by
    have tags :
        (Sum.elim (fun _ : M.Layers w.pos => false) (D.L.tags (.leaf x))) = fun _ => false := by
      funext i
      cases i; rfl; exact hx
    let C := D.L.sheetOver (.leaf x) (D.L.cov n)
    have tc : 1 + M.a * (M.tr C - 1) = t := by
      rw [← ht]
      unfold C
      rw [Meter.sheetOver, D.L.diag_leaf, D.L.queries_leaf, ModeAlg.rent,ModeAlg.var,
        M.sandwich_apply, conjTranspose_conjTranspose,map_sub,map_smul,
        show M.tr (M.eye Unit) = 1 by simp [M.eye_eq], smul_eq_mul]
      ring
    rw [Badge.patch, D.jewel.prize _ _ _ _ D.badge h p.swap_swap,
      Meter.prize, tags, Meter.gems, ← p.badgeBottom_of M _ eq,
      D.L.bonuses_leaf,D.meter.individual hx,one_mul,D.L.queries_leaf,
      Matrix.mul_assoc, Matrix.neg_mul, ← M.rod_of _ _ _ col]
    rw [success,mul_assoc,mul_assoc]
    exact congrArg (fun z => _ * (_ * z))
      (pollen_badgeBottom_probe D.meter.laws D.a_eq pd y
        (D.hermitian_sheet _ (D.cov_pd (.refl _) h).hermitian) tc)

end Arc

class HeraldTheorem : Prop where
  herald {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
    {M : ModeAlg} (D : Arc M N) : D.Herald

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
