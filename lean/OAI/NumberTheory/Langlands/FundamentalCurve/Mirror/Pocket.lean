module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.StripeValue
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Oracle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sleeve
public import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-! A single matched sector (pocket) and its sheet functor. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open scoped Ac
open Var Spindle
set_option autoImplicit false

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
variable [Measured N] [Measured C] [TensorMeasured C]
variable {S : Stage M N C}


structure Pocket (S : Stage M N C) where
  w : Ctx Noise
  mat : Matching w
  pos : Nonempty w.pos
  ample : 0 < rk (S.matched mat)

namespace Pocket

variable (p : Pocket S)

@[instance_reducible] def load : AF N C := S.amp.toAF.seq (tLeft (S.matched p.mat).obj)

@[instance_reducible] def page (E : N) : Sheet S (p.load E) where
  w := p.w
  E := E
  ι := Unit
  r := ⟨fun _ => p.mat,fun _ => E,fun _ => aid _⟩
  inc := (S.matched p.mat).incl ⊗ₐ S.amp.map (aid E)

omit [Abel N] [Measured N] in
lemma valid (E : N) : (p.page E).Valid where
  inhabited := p.pos
  split := ⟨fun _ => aid _, fun _ => Mor.aid_seq _, fun h => (h (show _ = _ from Subsingleton.elim (α:=Unit) _ _)).elim⟩
  monic := by
    dsimp only [page]
    rw [AF.map_aid]
    exact (Sb.incl_monic _).tensor (IsoA.refl _).hom_monic
  range := by
    unfold Stage.carrier
    let : Unique (p.page E).ι := inferInstanceAs (Unique Unit)
    rw [Finset.univ_unique, Finset.sup_singleton]
    exact (p.page E).range_hem ()


lemma scales (h : S.Laws) : p.load.Scales (rk (S.matched p.mat)) :=
  (p.page 0).stripe_scales h ()

variable {E : N}

omit [Abel N] [Measured N] in
lemma exit_eq : (p.valid E).exit () = aid (p.load E) :=
  (p.valid E).monic.cancel.mp (((p.valid E).exit_inc ()).trans (Mor.aid_seq (p.page E).inc).symm)

lemma create [TensorMeasured N] {O : AlignCal.Oracle S} (h : S.Laws) (ho : O.Valid) :
    Nonempty (Pocket S) := by
  let x : Noise := ⟨1, by norm_num⟩
  refine ⟨_,.pair x x,⟨Sum.inl ()⟩,?_⟩
  change 0 < rk (S.pair x x)
  have r : rk ((O.pair x x).tensor (⊤ : Sb (tUnit N))) =
      rk ((S.pair x x).tensor (⊤ : Sb (S.amp (tUnit N)))) :=
    ho.rank (ho.pair _) (fun _ => x)
  rw [Sb.rk_tensor,Sb.rk_tensor,Sb.rk_top,Sb.rk_top,h.amp.len_eq,len_tUnit,
    mul_one,mul_one] at r
  obtain ⟨_,hc,he⟩ := ho.len_pair
  rw [←r,Sb.rk_eq,he]
  exact mul_pos hc (Real.rpow_pos_of_pos (by norm_num [Matching.det,x]) _)

end Pocket

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
