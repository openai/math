/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Tally.ConePair

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Tally
open NSA Growth

variable {K : Type*} [Field K] [LinearOrder K]

@[trop_unfold] def PlusBound (k x y : K) : Prop := x ≼ₐ[k] y ∧ 0 ≤ y
scoped notation:50 x:51 " ≼₊ " y:51 => PlusBound 2 x y
scoped notation:50 x:51 " ≼₊[" k "] " y:51 => PlusBound k x y

@[trop_unfold] def TotLittle (k x y : K) : Prop := (x = 0 ∨ x ≺ₐ[k] y) ∧ 0 ≤ y


variable [IsStrictOrderedRing K]

theorem PlusBound.cone (k : K) : ConeRel (PlusBound k) where
  zero := by trop
  add _ _ := by trop
  scale _ _ := by trop

theorem TotLittle.cone (k : K) : ConeRel (TotLittle k) where
  zero := by trop
  add _ _ := by trop
  scale _ _ := by trop

variable {I : Obj} {μ : HMeasure I} [HMeasure.SlimSupport μ] {s} [Support μ s]

instance (k) : Ascend (heval μ) (PlusBound k) := (PlusBound.cone k).ascendH
instance (k) : Ascend (heval μ) (TotLittle k) := (TotLittle.cone k).ascendH

variable {G : Scale} [G.ModMass μ]

instance (k) : Ascend (reval (G:=G) μ) (PlusBound k) := (PlusBound.cone k).ascendR
instance (k) : Ascend (reval (G:=G) μ) (TotLittle k) := (TotLittle.cone k).ascendR

end OAI.NumberTheory.RankCircuits.Tally

namespace OAI.NumberTheory.RankCircuits.Tally
open NSA Growth

example {G : Scale} {I : Obj.{0}} (s : HFinset I) [G.Light s]
    (x y : I → G.R) (lx : Legal x) (ly : Legal y)
    (h : ∀ i ∈ s, (x i).val ≼₊ (y i).val) :
    (Scale.sumOn s x).val ≼ (Scale.sumOn s y).val := by
  have e : Scale.sumOn s x ≼₊ Scale.sumOn s y := by
    focus_sum +ae
    intro i hi
    rtrop only [h i hi]
  rtrop only [e]

example {I : Obj.{0}} (μ : HMeasure I) [HMeasure.SlimSupport μ] (x y : I → ℝˢ)
    (lx : Legal x) (ly : Legal y) (k : ℝˢ)
    (h : ∀ i, x i ≼₊[k] y i) : heval μ x ≼₊[k] heval μ y :=
  summed[heval μ] h

end OAI.NumberTheory.RankCircuits.Tally
