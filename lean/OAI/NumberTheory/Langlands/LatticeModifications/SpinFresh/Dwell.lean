module

public import OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh.Bright
public import OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh.Methods.Stable
public import OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh.Pinch
import OAI.NumberTheory.Langlands.RotorRank

import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Order.Filter.Finite
import OAI.NumberTheory.Langlands.AcReassociation
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Dominance in graded affine tests

In `Methods.Stable` we got interpolating pencils with
cost control **for the same context at finitely many evaluations**.
In a graded test we can now *scale the constant term in the
context by the pencil argument*, at no cost, by dilation. Thus
the leading coefficient runs the very test we wanted on the
competitor (or a stand-in of identical cost). Semicontinuity
yields the comparison.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
namespace SpinFresh

variable {C N : Ac} [Tensor N]

variable (S : SemiAct C N) {X Z R : Tone C} {Y : N}

open SemiAct SemiAct.ProofTint

private abbrev carry (X : Tone C) (E : N) : Tone C :=
  ⟨_,fun n h => (S.right E).iso (X.dil n h)⟩

private def Up (X Z : Tone C) (a : Mor X.obj Z.obj) :=
  ∀ n h, a ≫ₐ (Z.dil n h).hom = n • ((X.dil n h).hom ≫ₐ a)

private lemma carry_even {a} (ha : Even X Z a) (E) :
    Even (carry S X E) (carry S Z E) (S.map a (aid E)) := by
  intro n h
  change _ ≫ₐ S.map _ (aid E) = S.map _ (aid E) ≫ₐ _
  rw [← iwr_seq,ha,iwr_seq]

public lemma wn {X Z : C} (n : ℕ) (a : Mor X Z) (E) :
    S.map (n • a) (aid E) = n • S.map a (aid E) :=
  map_nsmul ((S.right E).mapHom _ _) n a

private lemma pulse {f} (hf : Step S X Z (Y := Y) f)
    {E G} (g : Mor E (Y ⊗ₒ G)) :
    Up (carry S X E) (carry S Z G) (S.insert g f) := by
  intro n h
  change _ ≫ₐ S.map _ (aid G) = n • (S.map _ (aid E) ≫ₐ _)
  rw [SemiAct.insert,Mor.seq_assoc,Mor.seq_assoc,← iwr_seq,hf,wn,iwr_seq,
    seq_ns,seq_ns,raₐ% iwr_slide,raₐ% iwr_assoc_inv]

variable [Abel C] [QLinear C]
open Methods Filter

private lemma scale (ℓ : Length C ℝ)
    {a x} (ha : Even X Z a) (hx : Up X Z x)
    {n : ℕ} (h : 0 < n) :
    ℓ.rk (a+x) = ℓ.rk (n • a + x) := by
  rw [← ℓ.rk_epic_seq (X.dil n h).hom_epic,
    ← ℓ.rk_epic_seq (QLinear.isIso_nsmul_aid _ n h).epic]
  rw [ns_seq,Mor.aid_seq,Mor.seq_add,nsmul_add,← hx,← ha,
    ← ns_seq,← Mor.add_seq,ℓ.rk_seq_monic _ (Z.dil n h).hom_monic]

variable {S}
private lemma pen (ℓ : Length C ℝ)
    {a f} (ha : Even X Z a) (hf : Step S X Z (Y := Y) f)
    (p : Pen Y) {n : ℕ} (h : 0 < n) :
    ℓ.rk (B S a f (p.pt n)) =
      ℓ.rk (S.insert p.root f + n • B S a f p.lead) := by
  let i : Mor p.lead.carrier (Y ⊗ₒ p.lead.carrier) →+ _ :=
    .mk' (fun x => S.insert x f) (fun _ _ => insert_add ..)
  have e : S.insert (p.pt n).val f = S.insert p.root f + n • S.insert p.lead.val f :=
    (map_add i _ _).trans (congrArg (_ + ·) (map_nsmul i n _))
  rw [B,scale ℓ (carry_even S ha _) (pulse S hf _) h,e,B,
    nsmul_add,add_left_comm]

public theorem Match.affine {r ℓ} (spec : S.RotorSpec r ℓ)
    {v u : Spigot Y} (m : Match r v u)
    {a f} (ha : Even X Z a) (hf : Step S X Z (Y := Y) f) :
    ℓ.rk (B S a f u) ≤ ℓ.rk (B S a f v) := by
  apply le_of_forall_pos_le_add
  intro ε he
  let c : Context S Y := ⟨_,_,a,f⟩
  change c.cost ℓ u ≤ c.cost ℓ v + ε
  by_contra! g
  obtain ⟨k,hk⟩ :=
    exists_nat_gt (ℓ X.obj / (c.cost ℓ u - (c.cost ℓ v + ε)))
  apply ((div_lt_iff₀ (sub_pos.mpr g)).mp hk).not_ge
  obtain ⟨L,_,t⟩ := certify spec m
  obtain ⟨p,hp⟩ := (eventually_all.mpr (fun n : Fin (k+1) => t c c n he)).exists
  apply le_of_mul_le_mul_right _ (hp 0).1
  rw [mul_assoc,← spec.len]
  refine pinch_gap ℓ (S.insert p.root f) (B S a f p.lead) _ k ?_
  intro n hn hnk
  rw [← pen ℓ ha hf p hn]
  change _ + c.cost ℓ (p.pt n) ≤ c.cost ℓ p.lead
  rw [(hp 0).2.1,sub_mul]
  exact (add_le_add le_rfl (hp ⟨n, Nat.lt_succ_of_le hnk⟩).2.2).trans
    (le_of_eq (sub_add_cancel _ _))

end SpinFresh
end OAI.NumberTheory.Langlands.LatticeModifications
