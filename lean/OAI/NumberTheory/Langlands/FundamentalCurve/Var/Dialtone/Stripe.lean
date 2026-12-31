module

import OAI.NumberTheory.Langlands.TensorIsomorphisms
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Dialtone.Wire

/-!
# Approximation
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

variable {w w' : Ctx Noise} {V : Voice D} {g : Gallery D}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]

namespace Dialtone

open CategoryTheory.Langlands

variable (R : Dialtone g) (H : House g V C)
open AlignCal

abbrev Local := ∀ x, Sb (R.slot x)
abbrev Pair := ∀ x y, Sb (R.slot x ⊗ₒ R.slot y)

def stripe (l r : R.Local) : R.Pair := fun x y => (l x).tensor ⊤ ⊔ Sb.tensor ⊤ (r y)

def Bars (p : R.Pair) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (l r : J → R.Local),
    ∀ x y, p x y = Finset.univ.inf (fun j => R.stripe (l j) (r j) x y)

lemma bars_stripe (l r : R.Local) : R.Bars (R.stripe l r) := by
  refine ⟨Unit, inferInstance, fun _ => l, fun _ => r, fun _ _ => ?_⟩
  rw [show Finset.univ = {()} from rfl, Finset.inf_singleton]

lemma Bars.inf {R : Dialtone g} {p q} (hp : R.Bars p) (hq : R.Bars q) : R.Bars (p ⊓ q) := by
  obtain ⟨I,_,l,r,e⟩ := hp
  obtain ⟨J,_,s,t,f⟩ := hq
  refine ⟨I ⊕ J, inferInstance, Sum.elim l s, Sum.elim r t, fun x y => ?_⟩
  rw [Pi.inf_apply,Pi.inf_apply,e,f]
  apply eq_of_forall_le_iff
  intro
  simp only [le_inf_iff, Finset.le_inf_iff, Finset.mem_univ,true_implies]
  symm; exact Sum.forall

lemma bars_rect (l r : R.Local) :
    R.Bars (fun x y => (l x).tensor (r y)) := by
  convert (R.bars_stripe l ⊥).inf (R.bars_stripe ⊥ r) using 1
  funext x y
  rw [Pi.inf_apply,Pi.inf_apply,stripe,stripe,Pi.bot_apply,Pi.bot_apply,
    Sb.tensor_bot, Sb.bot_tensor, sup_bot_eq, bot_sup_eq,
    ← Spool.box_inf, inf_top_eq, top_inf_eq]

abbrev K (D : Arc M N) := Sb (D.B.coin ⊗ₒ D.B.coin)

def lay (k : K D) : R.Pair := fun x y => R.wire x y k

lemma wire_tensor (x y : Noise) (u v) :
    R.wire x y (u.tensor v) = (Sb.tensor ⊤ u).tensor (Sb.tensor ⊤ v) := by
  let e := IsoA.refl (R.source x ⊗ₒ D.B.coin)
  have h := weave_tensor e ⊤ (⊤ : Sb (R.source y)) u v
  simp only [weave,e,IsoA.tensor_refl,IsoA.trans_refl,IsoA.refl_hom,Mor.aid_push,
    Sb.top_tensor_top] at h
  rw [wire,tInterchange_inv]; exact h

lemma bars_lay (u v) : R.Bars (R.lay (D.B.stripe u v)) := by
  convert R.bars_stripe (fun _ => Sb.tensor ⊤ u) (fun _ => Sb.tensor ⊤ v) using 1
  funext x y
  rw [lay, Badge.stripe, wire, Sb.top_tensor, (tLeft_exact _).sub_sup, Mor.push_sup,
    ← Sb.top_tensor, ← Sb.top_tensor]
  erw [← wire, ← wire, wire_tensor, wire_tensor,
    Sb.top_tensor_top, Sb.top_tensor_top]; rfl

lemma lay_inf (k l : K D) : R.lay (k ⊓ l) = R.lay k ⊓ R.lay l := by
  funext x y
  rw [Pi.inf_apply,Pi.inf_apply]
  unfold lay wire
  rw [← (tInterchange ..).inv_monic.push_inf, ← Spool.box_inf, inf_idem]

def clasp (k : K D) := k ⊓ (tBraid ..).hom.push k

lemma bars_clasp {ι : Type} (J : Finset ι) (u v : ι → Sb D.B.coin) :
    R.Bars (R.lay (clasp (J.inf fun i => D.B.stripe (u i) (v i)))) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty,clasp,Mor.push_top,(tBraid ..).hom_epic.range,inf_top_eq]
    convert R.bars_rect ⊤ ⊤ using 1
    funext x y
    rw [lay,wire,Pi.top_apply,Pi.top_apply,Sb.top_tensor_top,Sb.top_tensor_top,
      Mor.push_top,(tInterchange ..).inv_epic.range]
  | @insert i J _ ih =>
    have h : (tBraid ..).hom.push (D.B.stripe (u i) (v i)) = D.B.stripe (v i) (u i) := by
      rw [Badge.stripe, Mor.push_sup,Sb.braid_push_tensor,Sb.braid_push_tensor,sup_comm]
      rfl
    rw [Finset.inf_insert,clasp,(tBraid ..).hom_monic.push_inf,h,
      inf_inf_inf_comm,lay_inf,lay_inf]
    exact ((R.bars_lay ..).inf (R.bars_lay ..)).inf ih

open Ranked
lemma dist_wire (x y : Noise) (k l : K D) :
    dist (R.wire x y k) (R.wire x y l) ≤ dist k l := by
  unfold wire
  refine (Mor.dist_push_le ..).trans ?_
  rw [dist_eq_rdist,dist_eq_rdist,rdist,rdist]
  simp only [gap, ← Spool.box_inf, inf_idem,Sb.rk_tensor,Sb.rk_top,len_tObj,len_source,one_mul]
  exact le_rfl

omit [Tensor N] [TensorMeasured N] in
private lemma inf_bound {X : N} (a b c d : Sb X) :
    dist (a ⊓ b) (c ⊓ d) ≤ dist a c + dist b d :=
  (le_add_of_nonneg_left dist_nonneg).trans (dist_sup_add_dist_inf ..)

lemma approx (ε : ℝ) (h : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (L B : J → R.Local), ∀ x y,
      (len N).sbDist (R.pair x y)
        (Finset.univ.inf fun j => R.stripe (L j) (B j) x y) ≤ ε := by
  obtain ⟨n,u,v,t⟩ := D.badge.approx (ε/2) (half_pos h)
  obtain ⟨J,_,L,B,e⟩ :=
    (R.bars_clasp Finset.univ u v).inf (R.bars_rect R.dot R.dot)
  refine ⟨J,‹_›,L,B,fun x y => ?_⟩
  rw [← Sb.dist_eq, R.pair_eq, ← e, Pi.inf_apply, Pi.inf_apply,lay]
  refine (inf_bound ..).trans ?_
  rw [dist_self, add_zero]
  refine (R.dist_wire ..).trans ((inf_bound ..).trans ?_)
  exact (add_le_add t.le ((Mor.dist_push_le ..).trans t.le)).trans (add_halves ε).le

end Dialtone
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
