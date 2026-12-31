module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Chime
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Permit

/-!
# Career accord
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Matching Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D} {E : N}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]
variable {w : Ctx Noise} {X Y : M.Sq w.pos} {x : M.Probe w.pos}
variable {σ : Type} [Fintype σ] {r : Roster w E σ}

lemma Arc.Legal.vault {m : Machine D.P} {X} (p : D.Legal m X) (R : ℝ) :
    ∃ k, 0 < k ∧ ∀ x, ‖x‖ ≤ R → ∃ B,
      D.Legal (m.plus .leaf) (M.attach X (M.col x) B) ∧ M.rent B ≤ k := by
  let W := M.inv (X - D.L.cov m)
  let B (x : M.Probe m.A.pos) := M.eye Unit + ((M.col x)ᴴ * W * (M.col x) + M.eye Unit)
  have col : Continuous (M.col (ι := m.A.pos)) :=
    continuous_pi (fun i => continuous_pi (fun _ => continuous_apply i))
  have c : Continuous (fun x => M.rent (B x)) := by
    refine continuous_const.mul (M.tr.continuous_of_finiteDimensional.comp ?_)
    unfold B
    fun_prop
  obtain ⟨k,h⟩ := (isCompact_closedBall 0 R).bddAbove_image c.continuousOn
  refine ⟨max 1 k, by positivity, fun x hx => ⟨B x, ?_,
    (h ⟨x,by simpa,rfl⟩).trans (le_max_right ..)⟩⟩
  unfold B W
  rw [p.plus_iff, ← M.attach_sub, sub_zero,M.pd_attach_left]
  refine ⟨p.margin.diff, ?_⟩
  rw [ModeAlg.schur,conjTranspose_conjTranspose]
  erw [add_sub_cancel_left,add_sub_cancel_left]
  exact M.pd_eye

lemma Gallery.turn_range (g : Gallery D) (p : M.PSD Y) :
    ∀ᶠ h in 𝓝[≥] (0:ℝ), ∀ m : Matching w, M.PD (m.one M ((g.star w).turn Y h)) := by
  let A := ((5/2:ℝ) • M.eye _ - center M w)
  have q : M.PD A := center_lt ..
  have c : Tendsto (fun h : ℝ => A - h • Y) (𝓝[≥] 0) (𝓝 A) := by
    have s : Tendsto (fun x : ℝ => x) (𝓝[≥] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := A)).sub (s.smul (tendsto_const_nhds (x := Y)))
  filter_upwards [c.eventually q.near] with h w m
  refine Matching.pd_one ?_
  rw [Book.turn,g.swing_star, ← sub_sub]
  exact w (q.hermitian.sub (p.hermitian.smul (IsSelfAdjoint.all _)))

namespace Arc
variable (D)

def proceeds (r : Roster w E σ) (X Y : M.Sq w.pos) :=
  ∑ j, D.level r j X * M.eval ((r.mat j).price M X) Y

def income (r : Roster w E σ) (Y : M.Sq w.pos) (h : ℝ) (x : M.Probe w.pos) :=
  D.proceeds r (center M w + h • Y) (M.square x)

end Arc

namespace Voice.Audible
variable [SurfaceTheorem] [HeraldTheorem] [PriceTheorem]

lemma accord (v : V.Audible) (s : r.Split)
    (pd : ∀ m : Matching w, M.PD (m.one M X))
    {B k} (leg : D.Legal ((D.Mat w.shape).plus .leaf) (M.attach X (M.col x) B))
    (pk : 0 < k) (h : M.rent B ≤ k) :
    Accord V X (M.col x) (D.runner r .univ) k (D.proceeds r X (M.square x)) := by
  have e (t : ℝ) (a : ℝ≥0) (ha : k + max t 0 ≤ a) :
      V.price X (M.col x) t [(a,D.runner r .univ)] = D.bill r .univ X x t := by
    rw [← @Real.toNNReal_coe a]
    refine v.runner_price (s.apart _) (fun _ _ => pd _) leg t
      (lt_of_lt_of_le (by positivity) ha) ?_
    linarith [le_max_left t (0:ℝ)]
  refine ⟨fun t _ _ ha hb => (e t _ ha).trans (e t _ hb).symm, ?_⟩
  let neg j := -M.eval ((r.mat j).price M X) (M.square x)
  filter_upwards [eventually_all.mpr (fun j => eventually_ge_atTop (neg j))] with t l a ha
  have p : D.Legal (D.Mat w.shape) X := leg.plus_left
  rw [e t _ ha, Arc.proceeds, D.runner_mass (s.apart _) p (fun _ _ => pd _),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [max_eq_left (neg_le_iff_add_nonneg.mp (l j))]
  ring

lemma box (v : V.Audible) (s : r.Split) (p : M.PSD Y) (R : ℝ) :
    ∃ k, OnBox (g.star w) V (D.runner r .univ) Y (D.income r Y) k R := by
  have leg := (g.star w).legal
  rw [g.X_star] at leg
  obtain ⟨k,pk,b⟩ := leg.vault R
  use k
  filter_upwards [g.turn_range p,self_mem_nhdsWithin] with h t (ph : 0 ≤ h) x hx
  obtain ⟨B,l,c⟩ := b x hx
  rw [Book.link,g.aim_star,M.eye_mul,Arc.income, ← g.swing_star]
  refine v.accord s t (l.mono ?_) pk c
  rw [Book.turn,g.swing_star, ← M.attach_sub, sub_self,sub_self, add_sub_cancel_left]
  exact (p.smul ph).attach_zero M.psd_zero

end Voice.Audible
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
