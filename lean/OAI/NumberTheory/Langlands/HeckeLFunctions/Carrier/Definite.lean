module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Gamma
public import OAI.NumberTheory.Langlands.HeckeLFunctions.WeightBasic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Definite representatives (§13). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Forms CategoryTheory Filter Topology
open scoped RealInnerProductSpace
attribute [local instance low] InnerProductSpace.complexToReal

/-- Axis stable spaces together with placements from unary. -/
structure Stand (n : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  St : Fin n → Type
  [norm (i) : NormedAddCommGroup (St i)]
  [ips (i) : InnerProductSpace ℂ (St i)]
  [complete (i) : CompleteSpace (St i)]
  I (i) : H →ₗᵢ[ℝ] St i

attribute [instance] Stand.norm Stand.ips Stand.complete

variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Stand.put (S : Stand n H) : Legs n H →ₗᵢ[ℝ] PiLp 2 S.St where
  toFun u := WithLp.toLp _ fun i => S.I i (u i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ((S.I i).norm_map _)

/-- The data of a many-leg actor/carrier used for defining definite representatives. -/
structure Disk (k : Type) [Field k] [Points k] (S : Stand n H) where
  R : CommAlgCat.{0} k
  a : Trop.Price k R
  fee : Fin n → Trop.Price k R
  v (i : Fin n) : Phi R →+ S.St i

namespace Disk

variable {k : Type} [Field k] [Points k] {S : Stand n H} (D : Disk k S)

abbrev Q := D.a.q
abbrev V := D.Q.H

def vec : Phi D.R →+ PiLp 2 S.St where
  toFun p := WithLp.toLp _ (fun i => D.v i p)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

@[no_expose] def project : D.V →L[ℝ] PiLp 2 S.St := D.Q.lift D.vec

/-- Candidate for definite section over leg space. -/
@[no_expose] def j : Legs n H →L[ℝ] D.V :=
  D.project.adjoint ∘L S.put.toContinuousLinearMap

/-- A definite representative for u. -/
structure Definite (u : Legs n H) (p : D.V) : Prop where
  vec : D.project p = S.put u
  norm : ‖p‖ = ‖u‖

def Anchored : Prop := ∀ u, ∃ p, D.Definite u p

structure Valid : Prop where
  many : Trop.ManyUnits k D.R
  price (d) : D.a d = ∑ i, D.fee i d
  bound (i p) : ‖D.v i p‖ ^ 2 ≤ (D.fee i).q p

namespace Valid

variable {D} [Points.HeightAPI k] (h : D.Valid)
include h

theorem sum_q (p) : ∑ i, (D.fee i).q p = D.Q p := by
  obtain ⟨d,hd⟩ := Phi.exists_lift h.many.isFlatRing p
  simp_rw [Q, Trop.Price.q_lift _ h.many hd, h.price]

private theorem vec_one (p) : ‖D.vec p‖ ≤ 1 * D.Q.norm p := by
  rw [one_mul, ← RatPSD.norm_of]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [RatPSD.norm_of_sq, ← h.sum_q, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => h.bound i p

theorem project_of (p) : D.project (D.Q.of p) = D.vec p := D.Q.lift_of h.vec_one p

theorem project_le : ‖D.project‖ ≤ 1 := D.Q.norm_lift_le zero_le_one h.vec_one

theorem j_le : ‖D.j‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (by rw [LinearIsometryEquiv.norm_map]; exact h.project_le)).trans S.put.norm_toContinuousLinearMap_le)

theorem j_norm_le (u) : ‖D.j u‖ ≤ ‖u‖ :=
  (D.j.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) h.j_le)

theorem gap_nonneg (u) : 0 ≤ ‖u‖ ^ 2 - ‖D.j u‖ ^ 2 :=
  sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h.j_norm_le _) 2)

omit h [Points.HeightAPI k] in
theorem gap_eq (u) (p : D.V) :
    ‖u‖ ^ 2 - ‖D.j u‖ ^ 2 + dist p (D.j u) ^ 2 =
      ‖p‖ ^ 2 + ‖u‖ ^ 2 - 2 * ⟪D.project p, S.put u⟫ := by
  rw [dist_eq_norm_sub, norm_sub_sq_real, ← ContinuousLinearMap.adjoint_inner_right]
  change _ = _ - 2 * ⟪p, D.j u⟫
  ring

theorem gap_of (u) (p) :
    ‖u‖ ^ 2 - ‖D.j u‖ ^ 2 + dist (D.Q.of p) (D.j u) ^ 2 =
      D.Q p + ‖u‖ ^ 2 - 2 * ∑ i, ⟪D.v i p, S.I i (u i)⟫ := by
  rw [gap_eq, h.project_of, RatPSD.norm_of_sq, PiLp.inner_apply]
  rfl

theorem eq_j {u p} (hp : D.Definite u p) : p = D.j u := by
  have := gap_eq u p
  rw [hp.norm, hp.vec, real_inner_self_eq_norm_sq, LinearIsometry.norm_map] at this
  have z : dist p (D.j u) ^ 2 ≤ 0 := by linarith [h.gap_nonneg u]
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm z (sq_nonneg _)))

theorem definite (ha : D.Anchored) (u) : D.Definite u (D.j u) :=
  let ⟨_,hp⟩ := ha u
  h.eq_j hp ▸ hp

theorem def_of_norm {u} (hu : ‖D.j u‖ = ‖u‖) : D.Definite u (D.j u) := by
  refine ⟨?_,hu⟩
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [norm_sub_sq_real, LinearIsometry.norm_map]
  have h1 : ‖D.project (D.j u)‖ ≤ ‖D.j u‖ :=
    (D.project.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) h.project_le)
  have h2 := gap_eq u (D.j u)
  rw [dist_self, hu] at h2
  rw [hu] at h1
  linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]

theorem anchored_of_single (hs : ∀ i x, ‖D.j (Legs.single ℝ i x)‖ = ‖x‖) :
    D.Anchored := by
  intro u
  have eu : D.project (D.j u) = S.put u := by
    rw [← Legs.sum_single ℝ u, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => (h.def_of_norm ?_).vec
    rw [hs, Legs.norm_single]
  exact ⟨_, eu, le_antisymm (h.j_norm_le u) (by
    rw [← S.put.norm_map u, ← eu]
    exact (D.project.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) h.project_le))⟩

/-- Test convergence with definiteness by the component inner product. -/
theorem approach_single (i) (x : H) (p : ℕ → Phi D.R)
    (hlim : Tendsto (fun r => D.Q (p r) + ‖x‖ ^ 2 - 2 * ⟪D.v i (p r), S.I i x⟫) atTop (𝓝 0)) :
    ‖D.j (Legs.single ℝ i x)‖ = ‖x‖ ∧
      Tendsto (fun r => D.Q.of (p r)) atTop (𝓝 (D.j (Legs.single ℝ i x))) := by
  let u := Legs.single ℝ i x
  have un : ‖u‖ = ‖x‖ := Legs.norm_single ..
  let g := ‖u‖ ^ 2 - ‖D.j u‖ ^ 2
  have e : Tendsto (fun r => g + dist (D.Q.of (p r)) (D.j u) ^ 2) atTop (𝓝 0) := by
    refine hlim.congr (fun r => ?_)
    change _ = ‖u‖ ^ 2 - _ + _
    rw [h.gap_of, un, Finset.sum_eq_single i]
    · rw [show u i = x by simp [u,Legs.single_apply]]
    · intro j _ ne; simp [u,Legs.single_apply,ne]
    · simp
  have z : g = 0 := le_antisymm
    (ge_of_tendsto' e fun r => le_add_of_nonneg_right (sq_nonneg _)) (h.gap_nonneg u)
  refine ⟨?_, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  · rw [← un]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp z).symm
  · simpa [z] using e.sqrt

end Valid
end Disk
end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
