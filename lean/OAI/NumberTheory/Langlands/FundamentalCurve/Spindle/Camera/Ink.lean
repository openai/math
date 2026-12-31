module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Dye

/-!
# Aggregated calibration
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]


open Reactor MeasureTheory
namespace Camera
variable (a : Camera U Λ H)

open LeafBox
variable (w)

lemma g_zero (j) :
    a.Value w (fun i k => (a.label w i k).g j) 0 :=
  (Value.sum fun l : w.pos => (a.inkG_val j).enter l).congr
    (fun i k => by rw [LeafBox.g,Finset.sum_apply]; rfl) (by simp)

lemma T_zero (j) :
    a.Value w (fun i k => (a.label w i k).T a.τ j) 0 :=
  (Value.sum fun l : w.pos => (a.inkT_val j).enter l).congr
    (fun i k => by rw [T,Finset.sum_apply]; rfl) (by simp)

lemma T_det :
    a.Value w (fun i k => det3 ((a.label w i k).T a.τ)) 0 := by
  let c i k j := a.inkT i (w.axis k j)
  have cell (j l) : a.Value w (fun i k => c i k j 0 * c i k l 1 - c i k j 2 * c i k l 2) 0 := by
    by_cases h : j = l
    · subst l
      simpa only [det3,sq] using a.inkT_det.enter j
    · simpa using ((a.inkT_val 0).sep h (a.inkT_val 1)).sub ((a.inkT_val 2).sep h (a.inkT_val 2))
  refine (Value.sum fun j => Value.sum (cell j)).congr ?_ (by simp)
  intros
  simp only [T,det3,sq,Finset.sum_apply,Finset.sum_mul_sum,Finset.sum_sub_distrib]
  rfl

lemma cov (j l) :
    a.Value w (fun i k => (a.label w i k).g j * (a.label w i k).T a.τ l)
      (gram (Fintype.card w.pos * M.a) j l) := by
  classical
  have cell (r s) : a.Value w
      (fun i k => a.inkG i (w.axis k r) j * a.inkT i (w.axis k s) l)
      (if r = s then gram M.a j l else 0) := by
    split
    · subst s; exact (a.ink_cross j l).enter r
    · rename_i h
      simpa using (a.inkG_val j).sep h (a.inkT_val l)
  refine (Value.sum fun r => Value.sum (cell r)).congr ?_ ?_
  · intros
    simp only [LeafBox.g,T,Finset.sum_apply,Finset.sum_mul_sum]
    rfl
  · simp
    unfold gram
    split_ifs <;> ring

lemma usage (x z : w.channel → ℝ) (d : ℝ)
    (e : ∀ j, dotProduct (x ∘ atRow j) (z ∘ atRow j) = 0) :
    a.Value w (fun i k => (d + ∑ j, quad (a.inkT i (w.axis k j)) (z ∘ atRow j)) *
      (a.label w i k).print (probe 0 x)) 0 := by
  let f (j) : a.Payoff .leaf := fun i k => quad (a.inkG i k) (x ∘ atRow j)
  let g (j) : a.Payoff .leaf := fun i k => quad (a.inkT i k) (z ∘ atRow j)
  have hf j : a.Value .leaf (f j) 0 := Value.evalQuad _ a.inkG_val
  have hg j : a.Value .leaf (g j) 0 := Value.evalQuad _ a.inkT_val
  have cell (r s) : a.Value w (fun i k => g r i (w.axis k r) * f s i (w.axis k s)) 0 := by
    by_cases h : r = s
    · subst s
      exact ((a.ink_diag (x ∘ atRow r) (z ∘ atRow r)).enter r).congr
        (fun _ _ => mul_comm ..) (by simp [e])
    · simpa using (hg r).sep h (hf s)
  refine (((Value.sum fun j => (hf j).enter (w := w) j).mul d).add
    (Value.sum fun r => Value.sum (cell r))).congr ?_ (by simp)
  intros
  rw [print_zero,add_mul,Finset.sum_mul_sum]
  rfl

def quota (d : ℤ) (z : w.channel → ℤ) (ℓ : w.pos → Λ) : ℝ :=
  ↑(d + dotProduct z ((wordToll a.τ w ℓ).mulVec z))

lemma quota_eq (d z ℓ) :
    a.quota w d z ℓ = d +
      ∑ j, quad (ofToll (a.τ (ℓ j))) (fun r => z (atRow j r)) := by
  unfold quota dotProduct
  push_cast
  rw [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have row (r : Fin 2) :
      ((wordToll a.τ w ℓ).mulVec z) (j,r) = ∑ k, a.τ (ℓ j) r k * z (j,k) := by
    classical
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,wordToll,ite_mul]
  simp [Fin.sum_univ_two,row,quad,ofToll,atRow,(a.fair.symm (ℓ j)).apply 0 1]; ring

lemma marked (x : w.channel → ℝ) (z : w.channel → ℤ) (d : ℤ)
    (e : ∀ j, (∑ k, z (j,k) * x (j,k)) = 0) :
    a.Value w (fun i k => a.quota w d z (a.label w i k).1 *
      (a.label w i k).print (probe 0 x)) 0 := by
  simp only [quota_eq]
  exact a.usage w x (fun k => z k) _ fun j => by rw [dotProduct_comm]; exact e j

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
