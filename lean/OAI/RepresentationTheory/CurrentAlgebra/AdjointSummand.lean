import OAI.Geometry.ExoticSphere.JetBounds.Characterization
import OAI.RepresentationTheory.Algebraic.TensorWords
import OAI.RepresentationTheory.CurrentAlgebra.TraceForm

/-!
The adjoint representation splits off from the tensor product of the standard representation with
its dual.
-/

/-! Adjoint occurrence in dual pair. -/

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2

open OAI.Geometry.ExoticSphere.AnnularWords OAI.Geometry.Skein.EnhancedSewing
open OAI.Geometry.ExoticSphere.JetBounds (dualPair)

def phasedRep {X : Type} [AddCommGroup X] [Module ℂ X] (ρ : RationalRep (GL2.coord True) X) :
    RationalRep (wordCoordinates .lifted) X :=
  ρ.changeCoordinates (wordCoordinates .lifted) fun v =>
    (ρ.poly v).mono (fun _ h => mem_coord.mpr
      ⟨(mem_coord.mp h).1, fun _ => (mem_coord.mp h).2 trivial⟩)

abbrev adjL := phasedRep adj

def pairIndexEquiv : BasisIndex × BasisIndex ≃ dualPair.cols where
  toFun p := ![p.1, p.2]
  invFun t := (t (0 : Fin 2), t (1 : Fin 2))
  left_inv _ := rfl
  right_inv t := by
    funext i
    change Fin 2 at i
    fin_cases i <;> rfl

/-- Adjoint lies in the two-letter representation. Explicit coordinates. -/
def unfoldPair : Col dualPair ≃ₗ[ℂ] M where
  toFun v := Matrix.of fun i j => v (pairIndexEquiv (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x t := x (pairIndexEquiv.symm t).1 (pairIndexEquiv.symm t).2
  left_inv v := funext fun t => congrArg v (pairIndexEquiv.apply_symm_apply t)
  right_inv _ := rfl

theorem pair_act (g : G) (i j a b : BasisIndex) :
    act dualPair g (pairIndexEquiv (i, j)) (pairIndexEquiv (a, b)) = g.val i a * g.inv b j := by
  unfold act
  rw [Matrix.of_apply]
  exact Fin.prod_univ_two _

theorem maps_unfoldPair :
    (word dualPair).Intertwines (phasedRep actMatrix) unfoldPair.toLinearMap := by
  intro g v
  ext i j
  change ((word dualPair g) v) (pairIndexEquiv (i, j)) =
    (g.val * (unfoldPair v) * g.inv) i j
  rw [word_act, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp pairIndexEquiv,
    Fintype.sum_prod_type]
  simp only [pair_act, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  show _ = g.val i a * v (pairIndexEquiv (a, b)) * g.inv b j
  exact mul_right_comm ..

def pairInc : TracelessMatrix →ₗ[ℂ] Col dualPair :=
  unfoldPair.symm.toLinearMap ∘ₗ traceless.subtype

def pairRet : Col dualPair →ₗ[ℂ] TracelessMatrix := tracelessPart ∘ₗ unfoldPair.toLinearMap

theorem maps_pairInc : adjL.Intertwines (word dualPair) pairInc :=
  maps_unfoldPair.symm.comp (fun _ _ => rfl)

theorem ret_inc (x : TracelessMatrix) : pairRet (pairInc x) = x := by
  change tracelessPart (unfoldPair (unfoldPair.symm x.val)) = _
  rw [LinearEquiv.apply_symm_apply, tracelessPart_val]

def adjointDiffOne (p : Prop) : Label p := ⟨⟨2, -1⟩, fun _ => by decide⟩

theorem finrank_V : finrank ℂ TracelessMatrix = 3 := by
  let l := Matrix.traceLinearMap (Fin 2) ℂ ℂ
  have ht : l.range = ⊤ := LinearMap.range_eq_top.mpr
    fun c => ⟨(c/2) • (1 : M), by simp [l]⟩
  have hk : l.ker = traceless :=
    Submodule.ext fun x => (mem_traceless x).symm
  have := l.finrank_range_add_finrank_ker
  rw [ht, hk, finrank_top, finrank_matrix] at this
  simp at this
  unfold TracelessMatrix
  exact Nat.add_left_cancel (n := 1) this

private theorem throughPair :
    ∃ u : ((adjointDiffOne True).idx → ℂ) ≃ₗ[ℂ] TracelessMatrix,
      (simple (adjointDiffOne True)).Intertwines adj u.toLinearMap := by
  let s := adjointDiffOne (.lifted = PhaseMode.lifted)
  obtain ⟨i, j, hi, _, h⟩ := summand_word dualPair s
    (by decide) le_rfl
  let b := unfoldPair.toLinearMap ∘ₗ i
  have hb : (simple s).Intertwines (phasedRep actMatrix) b :=
    maps_unfoldPair.comp hi
  let τ := Matrix.traceLinearMap (Fin 2) ℂ ℂ ∘ₗ b
  have ht : (simple s).Intertwines (RationalRep.trivial (wordCoordinates .lifted) ℂ) τ := by
    intro g v
    change (b _).trace = (b v).trace
    rw [hb]
    exact trace_Ad ..
  have hdim : finrank ℂ (s.idx → ℂ) = 3 := by
    change finrank ℂ (Fin 3 → ℂ) = 3
    simp
  have ht0 : τ = 0 := by
    by_contra hn
    have := τ.finrank_le_finrank_of_injective
      ((weyl _).simple_injective _ ht hn)
    simp [hdim] at this
  let c := LinearMap.codRestrict traceless b (fun x =>
    (mem_traceless _).mpr (LinearMap.congr_fun ht0 x))
  have hc : Function.Injective c := by
    intro x y e
    have e' : i x = i y := unfoldPair.injective (congrArg Subtype.val e)
    simpa only [← LinearMap.comp_apply, h, LinearMap.id_apply] using congrArg j e'
  refine ⟨LinearEquiv.ofBijective c ⟨hc,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hdim.trans finrank_V.symm)).mp hc⟩, ?_⟩
  exact fun g v => Subtype.ext (hb g v)

def basisEquiv : (Fin 3 → ℂ) ≃ₗ[ℂ] TracelessMatrix := throughPair.choose

theorem maps_unpack :
    (simple (adjointDiffOne True)).Intertwines adj basisEquiv.toLinearMap := throughPair.choose_spec

theorem maps_unpackL :
    (simple (adjointDiffOne _)).Intertwines adjL basisEquiv.toLinearMap := maps_unpack

end

end OAI.RepresentationTheory.CurrentAlgebra
