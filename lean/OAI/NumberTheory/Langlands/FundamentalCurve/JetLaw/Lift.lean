module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSpecAPI
public import OAI.NumberTheory.Langlands.SpCylAPI
public import OAI.Combinatorics.Langlands.ScalesGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice

/-!
# Varying-box free mask in a germ
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open ArithmeticIntersections Arith Filter

variable {R : Arith} {P : PrimePlaces R}

section

variable (p : Nat.Primes) (d : ℝ) (A B : R.Bundle)

/-- Left-feature lifted into the joint window, above a mask. -/
def lift (Y : B.Cut) (Z : Sb (P.reduceDepth p d A.obj)) :
    Sb (P.reduceDepth p d (A.tensor B).obj) :=
  (P.place p).rgt (depthLo p d) 0 A B (P.spDepth p d B Y) ⊔
    (P.place p).lft (depthLo p d) 0 A B Z

theorem gap_lift [SpCylAPI] [(P.spec p).Good] (e : P.Eval p) (Y : B.Cut) (U V) :
    e.gap (lift (P := P) p d A B Y U) (lift p d A B Y V) =
      (B.rank - rk Y) * e.gap U V :=
  (SpCylAPI.family (P.spec p) (depthLo p d) 0 B A).right.gap_sup e Y U V

end

namespace Lift

open Combinatorics.Langlands

variable (γ : ReturnGerm P) (d : ℝ) (A : R.Bundle) (B : PIndex P → R.Bundle)
variable (Y : ∀ i, (B i).Cut)

abbrev joint (i : PIndex P) : R.C :=
  P.reduceDepth i.2.1 d (A.tensor (B i)).obj

def map : γ.Cut A d → γ.UCut (joint d A B) :=
  γ.mapCut fun i => lift i.2.1 d A (B i) (Y i)

/-- Free-mask comparison in a varying local box. -/
structure Laws (k : ℝ) : Prop where
  scales : ScalesGap k (map γ d A B Y)
  top : map γ d A B Y ⊤ = ⊤
  cutOf (U) : map γ d A B Y (γ.cutOf U) =
    γ.cutOf fun i => lift i.2.1 d A (B i) (Y i) (U i)

theorem laws [SpCylAPI] [GermRankAPI] (hg : γ.Good) (v : γ.Valid (joint d A B))
    (k) (hk : ∀ᶠ i in γ.filter, (B i).rank - rk (Y i) = k) :
    Laws γ d A B Y k := by
  let m (i : PIndex P) : Sb (P.depthFam d A.obj i) → Sb (joint d A B i) :=
    lift i.2.1 d A (B i) (Y i)
  have eq (U V) : gap (γ.cutOf fun i => m i (U i)) (γ.cutOf fun i => m i (V i)) =
      gap (γ.cutOf U) (γ.cutOf V) * k := by
    rw [mul_comm]
    apply tendsto_nhds_unique (v.tendsto_gap ..)
    apply (((γ.depthValid A d).tendsto_gap U V).const_mul k).congr'
    filter_upwards [hk,hg.eventually_spec] with i hi _
    simp only [m, PPoint.scaledGap, gap_lift, hi, mul_div_assoc]
  have rep (U) : map γ d A B Y (γ.cutOf U) = γ.cutOf fun i => m i (U i) := by
    unfold map ReturnGerm.mapCut
    apply le_antisymm <;> rw [← gap_eq_zero, eq, γ.cutOf_out, gap_self, zero_mul]
  refine ⟨⟨?_⟩,?_,rep⟩
  · intro x y
    unfold map ReturnGerm.mapCut
    rw [eq, γ.cutOf_out, γ.cutOf_out]
  · rw [← γ.cutOf_top, rep, ← γ.cutOf_top]
    simp only [m,lift,Place.lft_top,sup_top_eq]

end Lift

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
