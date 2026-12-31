module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Desk
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Head

/-!
# Estimate for one step of rank loss

R (painted on a passive axis I) projects along axis map f : I → J
isomorphically onto a full room. Suppose R is **free of high tolls**
at this desk (below stated after adding passive E).
At target U on passive axis E, accumulated loss b
is rk U − rk(R ∩ U), cylinders in the intersection.

Given h, **low** toll is at (h,h). Always:

* low toll of intersection ≥ low(U) − hb, via projection;
* low toll of sum ≥ (L−1) low(U) − hb, via exchange
  along f with the U cylinder over J. (L = length of I.)

Thus high toll of intersection ≤ low(U) + L (high(U) − low(U)) + hb,
by submodularity. So approximates low(U) if near-saturated.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {X E F G H I J K : N}

open Wings
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m n : Machine D.P}

lemma Arc.Scope.wing {U : Sb (n.amb ⊗ₒ E)} (hu : D.Scope n U) (I) :
    D.Scope n (wing U (⊤ : Sb I)) :=
  (wing_mono (show U ≤ lid _ _ from hu) le_rfl).trans (lid_wing ..).le

def loss (R : Sb (X ⊗ₒ I)) (U : Sb (X ⊗ₒ E)) :=
  rk U - rk (matchin R U)

namespace Desk
variable (d : Desk V n)

private lemma near {h} {A B : Sb (n.amb ⊗ₒ E)} (ha : D.Scope n A)
    (hb : D.Scope n B) (ph : 0 ≤ h) :
    d.fee h h A ≤ d.fee h h B + h * rdist A B := by
  rw [rdist,mul_add]
  exact d.lip ha hb ph ph

variable {R : Sb (n.amb ⊗ₒ I)} {f : Mor I J} (hr : Head (D.S.rel n) R f)
variable {U : Sb (n.amb ⊗ₒ E)} (hu : D.Scope n U)
include hr hu

lemma match_est {h} (ph : 0 ≤ h) :
    d.fee h h U - h * loss R U ≤ d.fee h h (matchin R U) := by
  have e := d.near (hu.wing J) ((hr.push_match U).1.trans (hu.wing J)) ph
  rw [d.amp hu, rdist_comm, rdist_of_le (hr.push_match U).1, (hr.push_match U).2,
    wing_top_rank, hr.len, mul_one,mul_one] at e
  exact (sub_le_iff_le_add.mpr e).trans
    (d.push (inf_le_right.trans (hu.wing I)) ph ph (E ◁ₐ f))

lemma sum_est {h} (ph : 0 ≤ h) :
    (len N I - 1) * d.fee h h U - h * loss R U ≤
        d.fee h h (sail R E ⊔ wing U ⊤) := by
  let C := sail R E ⊔ wing U ⊤
  let Y := wing U (⊤ : Sb J)
  let g := n.amb ◁ₐ (E ◁ₐ f)
  have hc : D.Scope n C := sup_le (hr.sail_le _) (hu.wing I)
  have hy := hu.wing J
  have hh : high g C Y = lid (D.S.rel n) _ := by
    apply le_antisymm (lid_high hc hy _)
    rw [← hr.sail_full]
    exact (g.push_mono le_sup_left).trans le_sup_left
  have hl : wing U ⊤ ≤ low g C Y := by
    refine le_inf le_sup_right (Mor.push_le_iff.mp ?_)
    unfold g
    rw [wing_pushR]
    exact wing_mono le_rfl le_top
  have lr : rdist (wing U ⊤) (low g C Y) = loss R U := by
    have e := rk_sort g C Y
    have e₁ : rk Y = rk U := by unfold Y; rw [wing_top_rank, hr.len,mul_one]
    rw [hh,lid_rank,len_tObj,hr.len,mul_one,e₁] at e
    have e₂ : rk (D.S.rel n) * len N E - rk (matchin R U) =
        rk C - rk (wing U (⊤ : Sb I)) := by
      simpa only [gap,sail_rank,hr.rank,C,matchin] using gap_eq (sail R E) (wing U ⊤)
    rw [rdist_of_le hl,loss]
    linarith only [e,e₂]
  have p : d.fee h h (low g C Y) ≤ d.fee h h C + d.fee h h U := by
    refine (le_add_of_nonneg_right (d.nonneg (lid_high hc hy (E ◁ₐ f)) ph ph)).trans
      ((d.exchange hc hy (add_nonneg ph ph) _).trans ?_)
    rw [d.amp hu,hr.len,mul_one]
  have q := d.near (hu.wing I) (B := low g C Y) (inf_le_left.trans hc) ph
  rw [lr,d.amp hu] at q
  change _ ≤ d.fee h h C
  linarith only [p,q]

/-- One step, high toll of intersection; assuming R itself is free here. -/
lemma increment {h t s} (ph : 0 ≤ h) (pt : h ≤ t) (ps : h ≤ s)
    (fr : d.fee t s (sail R E) = 0) :
    d.fee t s (matchin R U) ∈ Set.Icc
      (d.fee h h U - h * loss R U)
      (d.fee h h U + len N I * (d.fee t s U - d.fee h h U) + h * loss R U) := by
  have hr' : D.Scope n (sail R E) := hr.sail_le _
  have hu' := hu.wing I
  refine ⟨(d.match_est hr hu ph).trans
    (d.mono (inf_le_left.trans hr') (add_nonneg ph ph) pt ps), ?_⟩
  have p := d.lattice hr' hu' (add_nonneg (ph.trans pt) (ph.trans ps))
  rw [fr,d.amp hu] at p
  have q := (d.sum_est hr hu ph).trans (d.mono (sup_le hr' hu') (add_nonneg ph ph) pt ps)
  unfold matchin
  linarith only [p,q]

end Desk
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
