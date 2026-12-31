module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Office.CastWet
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Box
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Prices in the post office
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections Fwd.Delivery
open scoped Ac
variable {A : Arith} [A.Full] {P : PrimePlaces A} {t : Terrain} {L : ℝ} {T : ETape P L}

open Fwd
namespace Office
variable (h : Office T) {x : Letter t T}
include h

lemma noble_bill (n : x.Noble) : x.Bill := by
  intro ε hε _ _ _ _
  obtain ⟨C,hC,hb⟩ := price_box h.v
  refine ⟨C,hC, fun i s _ => ?_⟩
  have e := mul_pos hε i.box.val.mass_pos
  refine ⟨_, (x.g i).le, ?_, ?_, ?_⟩
  · rw [rdist_self]; exact e.le
  · have hx : Paid (T.T i.w) (x.base i.w) 0 := by
      rw [Paid,(n.back.clear i.pos.le : (T.T i.w).d _ = 0), neg_zero,EReal.coe_zero]
    rw [h.base_g n, ← zero_add (C * _)]
    exact paid_mix hx (hb i.broad) (h.v.neutral i.pos.le) false
  · rw [h.strict n,rdist_self]
    exact (add_pos (mul_pos (sub_pos.mpr s.lt) e)
      (mul_pos hC (tariff_pos h.v.short _ i.pos.le))).le

lemma bill (k : x.Weak) : x.Bill := k.elim (h.noble_bill) (fun g => g.1.bill)

lemma cheap (k : x.Weak) : x.glyph.Cheap .broad T.mult := by
  rw [h.m]
  intro ε hε
  by_cases le : t.L ≤ L
  swap
  · exact ⟨0, fun B e => False.elim (le (e.symm.trans_le B.val.band.len_le))⟩
  obtain ⟨p,hp⟩ := t.good_cofinite.exists_notMem
  let s : Glass t := ⟨⟨p,by simpa using hp⟩,0,1,zero_lt_one⟩
  obtain ⟨C,_,hb⟩ := h.bill k ε hε _ t.L_pos le (by linarith [t.L_pos])
  refine ⟨C * t.L * (1 + Real.log (2 / t.L)), fun B e => ?_⟩
  simp only [Zone.atWidth]
  let i : Page t L := ⟨B,_,h.base B⟩
  obtain ⟨V,f⟩ := hb i s e
  refine ⟨(T.evG B i.w).pull V, ?_, ?_⟩
  · rw [Letter.glyph,dite_eq_left (h.base B),mul_one]
    refine (Mor.dist_pull_le ..).trans (f.generic.trans ?_)
    exact mul_le_mul_of_nonneg_left (h.base B).le hε.le
  · rw [← d_ev h.v (h.base B),Mor.push_pull,inf_eq_left.mpr f.inside]
    apply le_trans f.paid
    apply le_of_eq
    congr 1
    simp only [i,tariff,Box.mass,e,Glyph.allowance,Glyph.budget]
    ring

def word (k : x.Weak) : Word t T T.mult :=
  ⟨x.glyph,h.weak_pure k,h.cheap k⟩

lemma write (k : x.Weak) : (h.atlas t).write (h.word k) = x.g :=
  funext (x.post h)

def lit (n : x.Noble) : Lit t T T.mult where
  toWord := h.word (Or.inl n)
  ink := x.ink
  spec := h.noble_ink n
  flat := h.flat n
  backed := h.backed n

lemma litUp (n : x.Noble) : (h.atlas t).LitUp x.g :=
  ⟨h.lit n,h.write (Or.inl n)⟩

def full (t : Terrain) (T : ETape P L) : Letter t T := ⟨⊤,⊤⟩

def empty (t : Terrain) (T : ETape P L) : Letter t T := ⟨⊥,⊥⟩

lemma endpoints (t : Terrain) : (h.atlas t).LitUp ⊤ ∧ (h.atlas t).LitUp ⊥ := by
  have m : (full t T).Fixed := by
    refine ⟨1, ⟨h.dry_rank,fun i s _ => h.wet_rank i s⟩, fun _ => ⊤,
      ?_,?_,fun _ {_ _} _ _ => le_top, fun _ => le_top, ?_⟩
    · intro w e
      rw [Arith.Bundle.Clear,Arith.Bundle.d_top,(h.v.neutral e).deg,EReal.coe_zero]
    · intro w e
      rw [one_mul,h.top_rank e]
    · intro i s j
      rw [h.v.places.sp_top (Set.mem_univ _)]
      exact le_top
  have n : (empty t T).Fixed := by
    refine ⟨0, ⟨fun _ => rk_bot,fun _ _ _ => rk_bot⟩, fun _ => ⊥,
      fun _ => Arith.Bundle.d_bot _,?_,fun _ {_ _} _ _ => (Mor.push_bot _).le,
      fun _ => le_rfl, fun _ _ _ => bot_le⟩
    intro w _
    rw [zero_mul,Sb.rk_bot]
  exact ⟨h.litUp (x := full t T) ⟨m,_,n,fun _ => isCompl_top_bot⟩,
    h.litUp (x := empty t T) ⟨n,_,m,fun _ => isCompl_bot_top⟩⟩

end Office

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
