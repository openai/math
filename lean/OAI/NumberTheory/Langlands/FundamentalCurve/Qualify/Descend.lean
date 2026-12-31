module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.AllTests.Tests
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeSampleBasic

/-!
# Descended orbits are scalar
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac
open Jet

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

theorem scalar_of_lift [MotionAPI] (read : ReadsAll B) (hd : IsCover B D)
    (H : Subgroup (TimeGroup G))
    (onto : Function.Surjective (fun z : H => TimeGroup.scalar (z : TimeGroup G)))
    (M : PrimeMotion B.P G) (vp : B.P.ValidOn M.retained)
    (sp : IsSparse M.retainedᶜ) (ha : ∀ p ∈ M.retained, ∀ e, M.alpha p e ∈ H)
    (h : AllTests D M) (A : B.R.N) (Y : (B.R.ofN A).Cut) (hy : Member D A Y)
    (F : TimeGroup Unit → (B.R.ofN A).Cut)
    (c : Continuous F)
    (lift : ∀ z ∈ H, F (TimeGroup.scalar z) = turn D A z Y) :
    Member B.D A Y := by
  let M₀ := PrimeMotion.trivial B.P Unit M.retained
  have est : HasEstimate M₀ (B.R.ofN A) F := by
    intro ε he
    obtain ⟨u, hu, est⟩ := h A Y hy ε he
    refine ⟨u,hu, ?_⟩
    intro p hp e x j
    obtain ⟨z,rfl⟩ := onto x
    have i : pitch p (M₀.h p e) = TimeGroup.scalar (M.alpha p e) := rfl
    dsimp only
    rw [i, ← map_zpow, ← map_mul, lift _ z.2,
      lift _ (H.mul_mem z.2 (H.zpow_mem (ha p hp e) _))]
    exact fun {_} hd => est p hp e z j hd

  have mat := MotionAPI.matching (M := M₀) vp est c (by
    intro x y w
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    obtain ⟨w,rfl⟩ := onto w
    rw [← map_mul, ← map_mul, lift _ (H.mul_mem x.2 w.2), lift _ (H.mul_mem y.2 w.2),
      lift _ x.2, lift _ y.2]
    exact hy.inv_dist x y w)
  have i : F 1 = Y := (lift 1 H.one_mem).trans hy.one
  refine read.scalar.core.mpr ⟨F, ⟨A.2,?_, c, ?_, ?_⟩, i⟩
  · intro x
    obtain ⟨x,rfl⟩ := onto x
    rw [lift _ x.2]
    exact (hy.move _).visible hd
  · intro x
    choose q hq using fun n : ℝ => onto (x * tauBack n)
    have eq : (fun n => F (x * tauBack n)) = (fun n => turn D A (q n) Y) := by
      funext n
      rw [← hq n]
      exact lift _ (q n).2
    rw [eq]
    refine hy.cheap hd _ ((scale_back_lim x).congr fun n => ?_)
    rw [← hq n]
    rfl
  · intro ε he
    obtain ⟨u,hu,h⟩ := mat ε he
    exact ⟨u,hu,fun z γ _ => h z γ (M₀.selected_of_sparse sp γ)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
