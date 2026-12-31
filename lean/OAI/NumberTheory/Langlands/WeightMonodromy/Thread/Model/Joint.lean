module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Stable
public import OAI.NumberTheory.Langlands.Rack.Weak
public import OAI.NumberTheory.Langlands.Preserves
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Stable.Second

/-!
# Joint tests on stable families

Second-order Jensen gives the quadratic criterion: stable generators
include the generating static raw charts and can test against them.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Model

open Rack Tensor Thermal Filter Topology

variable {K Ω : Type} [NormedField K] {T : Thermal K} [TopologicalSpace Ω]
  (M : Model T) (J : JensenTest Ω) (R : Subalgebra K (Ω → K))

def stableGens : Gens M.sys Ω :=
  fun A => {x | ∃ X : Ω → T.Raw A, Stable J R X ∧ ∀ s, M.pt (X s) = x s}

def centeredGens : Gens M.sys Ω :=
  fun A => {x | x ∈ M.stableGens J R A ∧ ∀ s, M.sys.Centered (x s)}

variable [SheetAPI] [ScoreAPI] [ThreadAPI] {J R}
  (ac : J.AC R) (ab : ∀ i w x, (T.τ i w).abs x = ‖x‖)

include ac ab

private lemma basis : Weak.Basis J (M.stableGens J R) where
  scalar A f hf := by
    have z : Stable J R (fun _ => (0 : T.Raw A)) := .const Raw.good_zero
    refine ⟨_, z.shift hf (ac.lc hf), fun s => ?_⟩
    rw [pt_shift _ Raw.good_zero,pt_zero]
  sum hx hy h := by
    obtain ⟨X,hX,e⟩ := hx
    obtain ⟨Y,hY,f⟩ := hy
    refine ⟨_, hX.sum hY h, fun s => ?_⟩
    rw [pt_sum _ (hX.good s) (hY.good s), e, f]
  mul hx hy := by
    obtain ⟨X,hX,e⟩ := hx
    obtain ⟨Y,hY,f⟩ := hy
    refine ⟨_, hX.mul hY, fun s => ?_⟩
    rw [pt_mul _ (hX.good s) (hY.good s), e, f]
  generates F h := M.generates F (by
    rintro _ _ ⟨X,hX,rfl⟩
    exact h ⟨_, .const hX, fun _ => rfl⟩)
  bounded hx := by
    obtain ⟨X,hX,e⟩ := hx
    exact (hX.bounded ac ab M).congr e
  defect hx := by
    obtain ⟨X,hX,e⟩ := hx
    rw [← funext e]
    exact sub_eq_zero.mpr (J.harmonic (hX.harmonic M))

variable [QuadraticAPI]

theorem joint : Joint J M.sys (M.stableGens J R) := by
  apply QuadraticAPI.joint (M.basis ac ab)
  intro A x hx B D h e t
  obtain ⟨X,hX,f⟩ := hx
  let y : T.Raw h.sum := ((0 : T.Raw B).shift (-t)).sum h 0
  have hy : y.Good := (Raw.good_zero.shift _).sum Raw.good_zero _
  have g s : M.pt ((X s).act e) = M.sys.act e (x s) := by
    rw [pt_act _ (hX.good s), f]
  have p : M.pt y = M.sys.sum h (shift 0 (-t)) 0 := by
    unfold y
    rw [pt_sum _ (Raw.good_zero.shift _) Raw.good_zero,
      pt_shift _ Raw.good_zero, pt_zero, pt_zero]
  simpa only [g,p] using ((hX.act e).second ac ab hy M).2

theorem sound : Sound J M.sys (M.centeredGens J R) where
  toJoint := (M.joint ac ab).mono (fun _ _ hx => hx.1)
  centered hx := hx.2
  continuous {A x} hx := by
    obtain ⟨⟨X,hX,e⟩,_⟩ := hx
    refine continuous_iff_continuousAt.mpr fun s => tendsto_const_nhds.congr' ?_
    obtain ⟨S,hS,f⟩ := hX.flat s
    filter_upwards [hS] with z hz
    rw [← e, ← e]
    exact (f (.id T) M (fun _ => z) (fun _ => hz)).symm

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Model
