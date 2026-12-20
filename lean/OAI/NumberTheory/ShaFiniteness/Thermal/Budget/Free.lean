module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Regret.Cell

/-!
## Fresh classical moment benchmark
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

omit [FlagTheory.{u}] in
lemma exp_second {B : Type*} {u : Filter B} {s : B → ℝ}
    (hs : Tendsto s u (𝓝 0)) (hp : ∀ b, 0 < s b) (x : ℝ) :
    Tendsto (fun b => (exp (s b*x) - 1 - s b*x) / s b^2) u (𝓝 (x^2/2)) := by
  have h := (hs.mul_const x).abs
  rw [zero_mul, abs_zero] at h
  have g := hs.mul_const (|x|^3*(4/(6*3)))
  rw [zero_mul] at g
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ g)
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with b hb
  have a := hp b
  have e := exp_bound hb (by decide : 0 < 3)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_mul, abs_of_pos a] at e
  rw [Real.dist_eq, div_sub' (by positivity), abs_div,
    abs_of_pos (sq_pos_of_pos a), div_le_iff₀ (by positivity)]
  ring_nf at e ⊢
  exact e

namespace Bin
variable (b : Bin D)

/-- Prelimit classical mixture; total mass ≤1, very close. -/
def E := Read.mixture (fun i => D.law (some i)) (fun i => b.m_nn (some i) b.I.snd_mem)

lemma E_run (f) : b.E f = 𝔼 i, b.m (some i) b.I.snd * D.law (some i) f :=
  Read.mixture_run ..

lemma E_const (c) : b.E (fun _ => c) = b.I.d b.X.game.b * c := by
  rw [E_run, Lab.d_b, Finset.expect_mul]
  exact avg_congr fun i => by rw [D.law_const]; rfl

lemma E_center : b.E (fun w => D.X w - D.R w) = 0 := by
  simp [E_run, Read.sub, D.X_mean, D.R_mean]

def free (s : ℝ) := b.E (fun w => exp (s * (D.X w - D.R w)))

end Bin

namespace Frame
variable (r : Frame D)

lemma lim_E {f : Bin D → D.Ω → ℝ} {g} (h : ∀ w, Tendsto (fun b => f b w) r.u (𝓝 (g w))) :
    Tendsto (fun b => b.E (f b)) r.u (𝓝 (r.E g)) := by
  simp_rw [Bin.E_run, E_run]
  exact tendsto_avg fun i => (r.lim_ν (some i) ⊤).mul ((D.law _).limit h)

/-- Limiting second-order gain even for classical probe information. -/
def baseline := r.E (fun w => (D.X w - D.R w)^2 / 2)

lemma baseline_ge : (1 - δ p) / 2 ≤ r.baseline := by
  rw [baseline, ← r.E_const ((1 - δ p) / 2), E_run, E_run]
  refine avg_le fun i => mul_le_mul_of_nonneg_left ?_ (r.ν_nn ..)
  rw [D.law_const, Read.div]
  exact div_le_div_of_nonneg_right (D.variance i) (by norm_num)

lemma lim_free {c : ℝ} (hc : 0 < c) :
    Tendsto (fun b => (b.free (b.t*c) - 1) / (b.t*c)^2) r.u (𝓝 r.baseline) := by
  have err : Tendsto (fun b => (1 - b.I.d b.X.game.b) / (b.t*c)^2) r.u (𝓝 0) := by
    have t := ((r.lim.pow 2).const_mul (K p)).div_const (c^2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div] at t
    refine squeeze_zero (fun b => div_nonneg (sub_nonneg.mpr b.btotal_le) (sq_nonneg _))
      (fun b => ?_) t
    have := b.pos
    field_simp
    linear_combination b.btotal_ge
  have main : Tendsto (fun b => b.E (fun w =>
      (exp (b.t*c*(D.X w - D.R w)) - 1 - b.t*c*(D.X w - D.R w)) / (b.t*c)^2))
      r.u (𝓝 r.baseline) :=
    r.lim_E (fun w => exp_second (r.lim_scale c) (fun b => mul_pos b.pos hc) _)
  rw [← sub_zero r.baseline]
  refine (main.sub err).congr fun b => ?_
  rw [Read.div, Read.sub, Read.sub, Read.mul, Bin.E_center, Bin.E_const, Bin.free]
  ring

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
