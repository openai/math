module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSections
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactPowerPaths
public import OAI.NumberTheory.Transcendence.MumfordTate.M.CuspSeries
public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Taylor data

Linear operations, shifts, pullback by powers. Kernel property at
zero for horizontal sections.
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH


open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)

open scoped PowerSeries

variable {B : L.Base} {m n : Type}

def initial (s : n → ℚ⟦X⟧) : n → ℂ :=
  fun i => qc (PowerSeries.constantCoeff (s i))

namespace Taylor

variable {f g : Route B → n → ℂ} {s t : n → ℚ⟦X⟧}

lemma congr (h : Taylor f s) (e : ∀ r, f r = g r) : Taylor g s := funext e ▸ h

lemma zero : Taylor (B := B) (n := n) (fun _ => 0) 0 :=
  ⟨fun _ => .zero, 1, one_pos, fun _ _ _ _ _ => HasCuspSum.zero⟩

lemma add (h : Taylor f s) (k : Taylor g t) :
    Taylor (fun r => f r + g r) (s + t) := by
  obtain ⟨d,hd,hm⟩ := h.matches_cusp
  obtain ⟨e,he,hn⟩ := k.matches_cusp
  exact ⟨fun i => (h.denom i).add (k.denom i),
    min d e, lt_min hd he, fun x hx p hp i =>
      HasCuspSum.add (hm x (lt_min_iff.mp hx).1 p hp i) (hn x (lt_min_iff.mp hx).2 p hp i)⟩

lemma mulVec [Fintype n] (h : Taylor f s) (A : Matrix m n ℚ) :
    Taylor (fun r => A.map qc *ᵥ f r) (A.map PowerSeries.C *ᵥ s) := by
  obtain ⟨d,hd,hm⟩ := h.matches_cusp
  have hc (q : ℚ) : L.PSDenom (PowerSeries.C q) := by
    simpa using L.PSDenom.polynomial (cp q)
  exact ⟨fun i => L.PSDenom.sum (fun j _ => (hc (A i j)).mul (h.denom j)),
    d, hd, fun x hx p hp i =>
      HasCuspSum.sum (fun j _ => HasCuspSum.C_mul (hm x hx p hp j) (A i j))⟩

lemma initial_mulVec [Fintype n] (A : Matrix m n ℚ) :
    initial (A.map PowerSeries.C *ᵥ s) = A.map qc *ᵥ initial s := by
  let g := (qc).comp (PowerSeries.constantCoeff (R := ℚ))
  change g ∘ (A.map PowerSeries.C *ᵥ s) = _
  rw [cast_mulVec, qcast]
  rfl

lemma vecMul [Fintype n] (h : Taylor f s) (A : Matrix n m ℚ) :
    Taylor (fun r => f r ᵥ* A.map qc) (s ᵥ* A.map PowerSeries.C) := by
  simpa only [transpose_map, mulVec_transpose] using h.mulVec Aᵀ

lemma X_mul (h : Taylor f s) :
    Taylor (fun r => r.z • f r) (fun i => PowerSeries.X * s i) := by
  obtain ⟨d,hd,hm⟩ := h.matches_cusp
  have hx : L.PSDenom PowerSeries.X := by simpa using L.PSDenom.polynomial X
  exact ⟨fun i => hx.mul (h.denom i), d, hd,
    fun x hx p hp i => HasCuspSum.X_mul (hm x hx p hp i)⟩

lemma divide (h : Taylor f s) (hz : initial s = 0) :
    ∃ s', Taylor (fun r => r.z⁻¹ • f r) s' := by
  obtain ⟨d,hd,hm⟩ := h.matches_cusp
  refine ⟨fun i => PowerSeries.mk (fun k => PowerSeries.coeff (k+1) (s i)),
    fun i => ?_, d, hd, fun x hx p hp i => ?_⟩
  · obtain ⟨b,hb,k⟩ := h.denom i
    exact ⟨b,hb,fun n => by rw [PowerSeries.coeff_mk]; exact k _⟩
  let a (k) := ((PowerSeries.coeff k (s i) : ℚ) : ℂ) * (x : ℂ)^k
  have a0 : a 0 = 0 := by
    unfold a
    rw [pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact congrFun hz i
  have ht : HasSum (fun n => a (n+1)) (f ⟨x,.mk p⟩ i) := by
    rw [hasSum_nat_add_iff, Finset.sum_range_one, a0, add_zero]
    exact hm x hx p hp i
  refine (ht.mul_left (x : ℂ)⁻¹).congr_fun fun j => ?_
  unfold a
  rw [PowerSeries.coeff_mk, pow_succ, ← mul_assoc _ _ (x : ℂ),
    mul_comm _ (x : ℂ), inv_mul_cancel_left₀ (B.ne_zero x)]

lemma power (h : Taylor f s) {C : L.Base} {e : ℕ} (u : Power C B e) :
    Taylor (fun r => f (u.route r)) (fun i => PowerSeries.expand e u.pos.ne' (s i)) := by
  obtain ⟨d,hd,hm⟩ := h.matches_cusp
  refine ⟨fun i => ?_, min d 1, lt_min hd one_pos, fun x hx p hp i => ?_⟩
  · obtain ⟨b,hb,k⟩ := h.denom i
    refine ⟨b,hb,fun n => ?_⟩
    rw [PowerSeries.coeff_expand]
    split
    · exact k _
    · rw [mul_zero]; exact isIntegral_zero
  obtain ⟨q,eq,hq⟩ := u.path_local hp.localPath
  rw [lt_min_iff] at hx
  have hy : ‖(u.map x : ℂ)‖ < d := by
    change ‖(x : ℂ)^e‖ < _
    rw [norm_pow]
    apply lt_of_le_of_lt _ hx.1
    exact (pow_le_pow_of_le_one (norm_nonneg _) hx.2.le (show 1 ≤ e from u.pos)).trans
      (pow_one _).le
  dsimp only [Power.route]
  rw [← eq, ← (mul_right_injective₀ u.pos.ne').hasSum_iff]
  · simp only [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul]
    exact hm _ hy q hq i
  · intro n hn
    rw [PowerSeries.coeff_expand_of_not_dvd, Rat.cast_zero, zero_mul]
    exact fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩

lemma residue [Fintype n] (h : Taylor f s) {N : Matrix n n ℚ[X]}
    (hf : HasD f (fun r => -(r.conn N *ᵥ f r))) :
    complexRes N *ᵥ initial s = 0 := by
  obtain ⟨d,hd,hm⟩ := h.matches_cusp
  let a (i k) := ((PowerSeries.coeff k (s i) : ℚ) : ℂ)
  let F (z : ℂ) (i) := ∑' k, a i k * z^k
  have hF (r : Route B) (hr : ‖r.z‖ < d) (hp : L.Base.LocalPath r.path) (i) :
      HasSum (fun k => a i k * r.z^k) (f r i) := by
    rcases r with ⟨x,p⟩
    obtain ⟨p,he,hp⟩ := hp
    dsimp only at he
    rw [← he]
    exact hm _ hr p hp i
  have h0 : F 0 = initial s := by
    funext i
    dsimp only [F]
    rw [(L.Base.hasSum_at_zero (a i)).tsum_eq]
    unfold a
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rfl
  have sm : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < min d B.cuspR :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp [hd,B.cuspR_pos]))
  have lift (z : ℂ) (hz : z ≠ 0) (hd : ‖z‖ < min d B.cuspR) :
      ∃ r : Route B, z = r.z ∧ ‖r.z‖ < d ∧ L.Base.LocalPath r.path := by
    rw [lt_min_iff] at hd
    let x : B.plane := ⟨z,B.plane_of_cusp (norm_pos_iff.mpr hz) hd.2.le⟩
    obtain ⟨p,hp⟩ := L.Base.exists_inCusp (x := x) hd.2
    exact ⟨⟨x,.mk p⟩,rfl,hd.1,hp.localPath⟩
  have ha : AnalyticAt ℂ F 0 := by
    refine AnalyticAt.pi (f := fun i z => F z i) (fun i =>
      analyticAt_of_eventually_hasSum (a := a i) ?_)
    filter_upwards [sm] with z hz
    simp only [sub_zero]
    apply Summable.hasSum
    by_cases e : z = 0
    · subst z
      exact (L.Base.hasSum_at_zero _).summable
    obtain ⟨r,rfl,hr,hp⟩ := lift z e hz
    exact (hF _ hr hp i).summable
  have ode : (fun z => N.map (evQ z) *ᵥ F z) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => -(evQ z B.line.d • deriv F z)) := by
    filter_upwards [self_mem_nhdsWithin, sm.filter_mono nhdsWithin_le_nhds] with z hn hz
    obtain ⟨r,rfl,hr,hp⟩ := lift z hn hz
    have k := (hf r).congr_of_eventuallyEq (f₁ := F) (by
      filter_upwards [r.eventually_z_near, L.Base.eventually_localPath_direct hp.target,
        continuous_norm.continuousAt.eventually (gt_mem_nhds hr)] with z e hq hz
      funext i
      rw [show F z = F (r.near z).z by rw [e]]
      exact (hF _ (by rwa [e]) (hp.trans hq) i).tsum_eq)
    rw [k.deriv, show F r.z = _ from funext (fun i => (hF _ hr hp i).tsum_eq)]
    dsimp only [Route.conn]
    rw [smul_neg, neg_neg, ← smul_mulVec, conn, smul_inv_smul₀ r.d_ne]
  have c (p : ℚ[X]) : ContinuousAt (fun z => evQ z p) 0 :=
    (p.hasDerivAt_aeval _).continuousAt
  have c₁ : ContinuousAt (fun z => N.map (evQ z) *ᵥ F z) 0 :=
    continuousAt_pi.mpr fun i => tendsto_finsetSum
      (f := fun j z => evQ z (N i j) * F z j) _ fun j _ =>
      (c _).mul (continuousAt_pi.mp ha.continuousAt j)
  have e : _ = -(evQ 0 B.line.d • deriv F 0) := tendsto_nhds_unique_of_eventuallyEq
    (c₁.tendsto.mono_left nhdsWithin_le_nhds)
    (((c B.line.d).smul ha.deriv.continuousAt).neg.tendsto.mono_left nhdsWithin_le_nhds) ode
  rwa [show N.map (evQ 0) = complexRes N from Matrix.ext fun _ _ => evQ_zero _,
    h0, (pole_iff _).mp B.zero_mem, zero_smul, neg_zero] at e

end Taylor
end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
