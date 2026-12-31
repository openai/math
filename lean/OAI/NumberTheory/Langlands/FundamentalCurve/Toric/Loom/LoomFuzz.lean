module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Loom.LoomWord
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FuzzRare
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.LoomWrap
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FairOps
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Probability estimates for recoded readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace Loom
variable (p : Loom)

open FinLaw Real
variable {v : p.Vec} (hv : p.Short v) {w : ℝ} (hw : w ∈ Set.Icc 0 1)

include hv hw

lemma fuzz_of_clear {A B : Type} (f : p.Word × p.Pair → A) (g : p.Word × p.Pair → B)
    (h : ∀ a, p.clear v a → ∀ b, p.clear v b → (f a = f b ↔ g a = g b)) :
    fuzz w f g ≤ 1/p.s.u^40000 := by
  apply (rare_fuzz hw.1 _ _ _ h).trans
  have pn := (unif _).prob_nonneg {a | ¬p.clear v a}
  have ln := Real.log_nonneg (one_le_size (p.Word × p.Pair))
  growth [p.huge, hw.1, hw.2, pn, p.rare_clear hv, ln, p.log_total]

lemma fuzz_alter (a : p.s.posn) :
    fuzz w Prod.fst (p.alter v a) ≤ 1/p.s.u^40000 := by
  apply p.fuzz_of_clear hv hw
  intro x hx y hy
  rw [p.alter_clear _ hx,p.alter_clear _ hy]

lemma fuzz_ride (a : p.s.posn) :
    let f : p.Word × p.Pair → _ := Prod.map (p.mask a) (fun z => z)
    fuzz w f (fun x => f (p.ride v x)) ≤ 1/p.s.u^40000 := by
  apply p.fuzz_of_clear hv hw
  intro x hx y hy
  dsimp only [Prod.map]
  rw [p.mask_ride _ hx,p.mask_ride _ hy,Prod.mk.injEq]
  conv_rhs => rw [Prod.mk.injEq]
  apply and_congr_left
  intro hs
  rw [hs,mul_left_inj]


lemma fuzz_ride_base (a : p.s.posn) (hk : key v a = 1) :
    fuzz w (fun x => p.mask a x.1) (fun x => p.mask a (p.ride v x).1) ≤
      1/p.s.u^40000 := by
  apply p.fuzz_of_clear hv hw
  intro x hx y hy
  rw [p.mask_ride _ hx,p.mask_ride _ hy]
  simp [target,hk]
end Loom
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
