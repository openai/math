module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom.Count
public import OAI.NumberTheory.Langlands.HarmonicLaw
public import OAI.NumberTheory.Langlands.UDual.FlowCasimir
import OAI.NumberTheory.Langlands.HeckeLFunctions.UniformMultiplicity
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.UOpsOps

/-!
# Count via the unit-interval estimate

Paper 3 §26
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom

open Analysis.Langlands Langlands


open Function Langlands.TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K]
variable {H : HilbRep (TimeGroup K)} (d : H.TimeDecomp)

variable (B : OpenSubgroup K)

private def drop : TimeGroup B →ₜ* K := B.subtypeₜ.comp (.snd _ _)

private def arrow (m : TimeMode K) (i : Fin (d.mult m)) :
    H.twistedFrom B (m.1.urep.comp (drop B)) m.2 :=
  HilbRep.From.mk (d.emb ⟨m,i⟩).toLinearMap (by
    intro z x
    change d.emb ⟨m,i⟩ (m.1.act (incl B z).2 x) =
      timeChar m.2 (incl B z).1 • H.ρ (incl B z) (d.emb ⟨m,i⟩ x)
    rw [← d.emb_act, ← map_smul]
    change _ = d.emb ⟨m,i⟩ (timeChar _ _ • m.act _ x)
    rw [m.act_apply, LinearMap.smul_apply, smul_smul, timeChar_mul_neg, one_smul])

variable [GalCompact K] [Stabilizers K] [FullLocal K] [HarmonicLaw H]

private lemma le_twisted (m : TimeMode K) :
    d.mult m ≤ H.twistedMult B (m.1.urep.comp (drop B)) m.2 := by
  have := HarmonicLaw.finite (H := H) B (m.1.urep.comp (drop B)) m.2
  have li : LinearIndependent ℂ (arrow d B m) := by
    let b := EuclideanSpace.basisFun (Fin m.dim) ℂ
    let v : m.Space := b ⟨0,m.1.dim_pos⟩
    apply LinearIndependent.of_comp (M' := H)
      { toFun := fun f => f v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    apply Orthonormal.linearIndependent
    change Orthonormal ℂ (fun i => d.emb ⟨m,i⟩ v)
    constructor
    · intro i
      rw [LinearIsometry.norm_map]
      exact b.orthonormal.1 _
    · intro i j h
      exact d.sum.OrthogonalFamily (show (⟨m,i⟩ : d.Index) ≠ ⟨m,j⟩ by simpa) v v
  simpa only [Fintype.card_fin, HilbRep.twistedMult] using li.fintype_card_le_finrank

variable [EulerBounds K] [UniformLaw K]

lemma window (q : LieQuotient K) : Window d q := by
  let u := ClosureHom.id ℚ
  obtain ⟨C,hC,h⟩ := uniform_multiplicity H (ι := u)
    (q.proj.comp (drop (KF K u)))
  refine ⟨C,hC, fun ρ a s hs => ?_⟩
  let σ := ρ.comp q.proj q.proj_surjective
  let X := σ.urep.comp (drop (KF K u))
  have hx : X.cl = ρ.val.comp (q.proj.comp (drop (KF K u))) := by
    change (σ.val.urep.comp _).cl = _
    rw [URep.cl_comp, URep.Class.urep_cl, ← URep.Class.comp_comp]
    rfl
  refine le_trans ?_ (h ρ X hx a s hs)
  apply Finset.sum_le_sum
  exact fun t _ => Nat.cast_le.mpr (le_twisted d (KF K u) (pull q (ρ,t)))


omit [GalCompact K] [Stabilizers K] [FullLocal K] [HarmonicLaw H]
     [EulerBounds K] [UniformLaw K] in
lemma Census.eigen (q : LieQuotient K) (h : Census d q) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (LieAlg q.G)) (c : UDual q.G → ℝ) (hc : ∀ ρ, UDual.Eigen ρ b (c ρ)) :
    Count (dim q.G) (fun m : TimeMode q.G => m.2^2 + c m.1) (size d q) := by
  obtain ⟨A,hA,w⟩ := UDual.casimir_le_of_eigen b
  apply resize h (A := A+1) (by linarith)
  intro m
  obtain ⟨hp,hc'⟩ := w m.1 _ (hc _)
  rw [height]
  nlinarith [mul_nonneg hA (sq_nonneg m.2)]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom
