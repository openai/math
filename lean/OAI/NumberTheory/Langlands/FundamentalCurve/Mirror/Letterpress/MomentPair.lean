module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Letterpress.PressRun
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-! Toll moments concatenate by iterated expectation. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle ED Code Torsion Filter Topology
open Matrix
open scoped Ac Space
set_option autoImplicit false
open Var
open scoped Classical

namespace Letterpress

variable {M : ModeAlg} {N C D : Ac.{0}}
variable [Tensor N] [Tensor C] [Abel C] [Tensor D] [Abel D]
variable [Measured C] [TensorMeasured C] [Measured D]
variable {S : Stage M N C} {Λ I : Type} {U : UFrame I}
variable {X : I → C} {r : Negative S X Λ} {z : D} (p : Print U r z)


open Marker

variable (τ : BaseToll Λ) [Fintype Λ]

lemma pull_entry {n : Type} [Fintype n] (L : Rows₂ n) (T : Matrix n n ℤ) (a b) :
    (Lᵀ * T * L) a b = (fun i => L i a) ⬝ᵥ T *ᵥ (fun j => L j b) := by
  rw [Matrix.mul_assoc]; rfl

def Sharp (w : Tree) :=
  ∀ L B, ∑ l, ((shifted (wordToll τ w) L B l).det : ℝ) * rk (cell p w l) =
    (B.det : ℝ) * ∑ l, rk (cell p w l)

variable {p τ} {w v : Tree}

lemma Sharp.balanced (h : Sharp p τ w) (hs : ∀ k, (τ k).IsSymm) :
    (press p w).Balanced (key r w) (wordToll τ w) where
  symm := Lane.symm τ hs w
  moment := h
  mean x := by
    let L := Matrix.of fun i => ![x i,0]
    let B : W₂ := !![0,0;0,1]
    have eq T : (B + Lᵀ * T * L).det = deg T x := by
      simp [B,L,Matrix.det_fin_two,pull_entry,deg]
    simpa only [shifted,eq,show B.det = 0 from by decide,Int.cast_zero,zero_mul] using h L B

def fork (Λ : Type) (w v : Tree) :
    ((w.pos → Λ) × (v.pos → Λ)) ≃ ((w.pair v).pos → Λ) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm


variable [TensorMeasured D]

lemma Sharp.pair (a : Sharp p τ w) (b : Sharp p τ v) : Sharp p τ (w.pair v) := by
  intro L B
  let e := fork Λ w v
  rw [←e.sum_comp,←e.sum_comp (fun l => rk (cell p _ l)),
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  let L₁ := Matrix.of fun i => L (Lane.fst w v i)
  let L₂ := Matrix.of fun i => L (Lane.snd w v i)
  have eq j k : shifted (wordToll τ _) L B (e (j,k)) =
      shifted (wordToll τ v) L₂ (shifted (wordToll τ w) L₁ B j) k := by
    rw [shifted,shifted,shifted,add_assoc]
    congr 1
    ext x y
    rw [Matrix.add_apply,pull_entry,pull_entry,pull_entry]
    exact Lane.bilinear_int τ (e (j,k)) _ _
  have size j k : rk (cell p _ (e (j,k))) = rk (cell p w j) * rk (cell p v k) := by
    rw [branch,Sb.rk_tensor];rfl
  simp only [eq,size]
  have b' j C :
      ∑ k, ((shifted (wordToll τ v) L₂ C k).det : ℝ) * (rk (cell p w j) * rk (cell p v k)) =
      (C.det : ℝ) * rk (cell p w j) * ∑ k, rk (cell p v k) := by
    simp_rw [mul_left_comm _ (rk (cell p w j)), ←Finset.mul_sum]
    rw [b]; ring
  simp_rw [b',←Finset.sum_mul]
  rw [a]
  simp_rw [←Finset.mul_sum,←Finset.sum_mul]
  ring

end Letterpress

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
