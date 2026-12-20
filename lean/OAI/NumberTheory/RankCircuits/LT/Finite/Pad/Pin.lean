module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Test
import OAI.NumberTheory.RankCircuits.XL.Auto.Elementary

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

namespace Surface
open GL2 Amp

variable {C : Carpet K s} (S : Surface C) {f : GL2 (Ade K) → ℂ}

open scoped Matrix

def curl (b : Bin K s) (hb : b ∈ C.weft) : C.grid :=
  ⟨!![0,b;0,0], (C.mem_grid _).mpr fun i j => by
    fin_cases i <;> fin_cases j <;> simp [Carpet.cell, hb]⟩

lemma chart_curl (b : Bin K s) (hb : b ∈ C.weft) :
    S.chart (curl b hb) = upper ((S.u⁻¹).val * b) := by
  ext : 1 <;> simp [chart_entries,curl]

lemma eigen_upper (b : Bin K s) (hb : b ∈ C.weft) :
    point (upper (Bin.send ((S.u⁻¹).val * b))) * S.W =
      Bin.ψ ((S.u⁻¹).val * b) • S.W := by
  have h := S.eigen (curl b hb)
  rw [aim,χ_chart,chart_curl,Bin.postG_upper,upper_b] at h
  exact h

lemma eigen_diag (t : (Bin K s)ˣ) (ht : (S.u⁻¹).val * (t.val - 1) ∈ C.warp) :
    point (Bin.postG (diagA t)) * S.W = S.W := by
  let x : C.grid := ⟨!![(S.u⁻¹).val * (t.val - 1), 0;0,0],
    (C.mem_grid _).mpr fun i j => by fin_cases i <;> fin_cases j <;> simp [Carpet.cell, ht]⟩
  have e : S.chart x = diagA t := by
    ext : 1 <;> simp [chart_entries,x]
  have h := S.eigen x
  rw [aim,χ_chart,e,diagA_b,AddChar.map_zero_eq_one,one_smul] at h
  exact h

lemma pad : Pad (s : Set Nat.Primes)ᶜ S.W where
  idem := S.idem
  selfadj := S.selfadj
  rooted := S.rooted
  level := S.level
  pin := by
    intro f hf he t ht
    refine or_iff_not_imp_left.mpr fun hne => ?_
    rw [← Bin.postG_read ht, map_diagA]
    refine S.eigen_diag _ ((C.dual _).mpr fun b hb => ?_)
    have e := congrArg (fun A : Amp (GL2 (Ade K)) => A (fun g => f (diagA t * g)))
      (S.eigen_upper b hb)
    rw [point_mul_apply _ _ (by fun_prop), Amp.smul_apply] at e
    have through (z : Bin K s) (g : GL2 (Ade K)) :
        f (diagA t * (upper (Bin.send z) * g)) =
          Bin.ψ (Bin.read s t.val * z) * f (diagA t * g) := by
      rw [← mul_assoc, diagA_mul_upper, mul_assoc, he, Bin.mul_send, Bin.ψ_def]
    simp_rw [through] at e
    rw [eval_left _ _ (by fun_prop)] at e
    have hψ := mul_right_cancel₀ hne e
    change Bin.ψ ((S.u⁻¹).val * (Bin.read s t.val - 1) * b) = 1
    rw [mul_comm (S.u⁻¹).val, mul_assoc, sub_mul, one_mul, AddChar.map_sub_eq_div, hψ]
    exact div_self (Bin.ψ.val_isUnit _).ne_zero

end Surface

end Pad

end OAI.NumberTheory.RankCircuits.LT
