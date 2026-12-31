module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cell
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Grid
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair

/-!
# Supermodular pricing of split blocks and boxes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


namespace BoxPrice
variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
variable (d : Degree L) {A B x y : L}

lemma sup_lower (h : Disjoint x y) : d x + d y ≤ d (x ⊔ y) := by
  simpa only [h.eq_bot,d.bot,add_zero] using d.supermod x y

lemma add (h : Disjoint A B) (a : d A = 0) (b : d B = 0) (c : d (A ⊔ B) = 0)
    (hx : x ≤ A) (hy : y ≤ B) : d (x ⊔ y) = d x + d y := by
  have p := d.supermod (y ⊔ A) B
  rw [b,add_zero,sup_inf_assoc_of_le _ hy,h.eq_bot,sup_bot_eq,sup_right_comm,
    sup_eq_right.mpr hy,sup_comm B,c,zero_add] at p
  have q := d.supermod (x ⊔ y) A
  rw [a,add_zero,sup_inf_assoc_of_le _ hx,(h.symm.mono_left hy).eq_bot,sup_bot_eq,
    sup_right_comm,sup_eq_right.mpr hx,sup_comm A,add_comm] at q
  exact (q.trans (add_le_add_right p _)).antisymm (sup_lower d (h.mono hx hy))

variable {C : Ac} [Abel C] [Measured C] {X : C}
variable {ι : Type} [Fintype ι]
variable (d : Degree (Sb X)) (S : Split X ι) (top : d ⊤ = 0) (hd : ∀ i, d (S.block i) = 0)
include top hd

lemma part (w : Set ι) : d (S.part w) = 0 := by
  have p (s : Set ι) : 0 ≤ d (S.part s) := by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => rw [S.part_empty,d.bot]
    | @insert i s hi _ ih =>
      rw [← Set.singleton_union,S.part_union]
      refine LE.le.trans ?_ (sup_lower d (S.disjoint_part (Set.disjoint_singleton_left.mpr hi)))
      rw [show d (S.part {i}) = 0 from hd i,zero_add]
      exact ih
  have c := S.compl_part w
  have q := sup_lower d c.disjoint
  rw [c.sup_eq_top,top] at q
  exact ((le_add_of_nonneg_right (p _)).trans q).antisymm (p w)

lemma split (K) (h : S.Stable K) : d K = ∑ i, d (K ⊓ S.block i) := by
  classical
  have p (w : Finset ι) : d (K ⊓ S.part w) = ∑ i ∈ w, d (K ⊓ S.block i) := by
    induction w using Finset.induction_on with
    | empty => simp
    | @insert i w hi ih =>
      rw [Finset.sum_insert hi,← ih,Finset.coe_insert,← Set.singleton_union,h.part_union]
      refine add d (S.disjoint_part (Set.disjoint_singleton_left.mpr hi))
        (hd i) (part d S top hd _) ?_ inf_le_right inf_le_right
      rw [← S.part_union]; exact part d S top hd _
  simpa using p Finset.univ

end BoxPrice

namespace BoxPrice

private lemma shift {x y : EReal} {a b u v : ℝ} (p : x + a ≤ y + b)
    (h : a + u = b + v) : x - u ≤ y - v := by
  change x + -(u : EReal) ≤ y + -(v : EReal)
  rw [← EReal.coe_neg,← EReal.coe_neg,show -u = a + (-(a+u)) by ring,
    show -v = b + (-(a+u)) by rw [h]; ring,EReal.coe_add,EReal.coe_add,← add_assoc,← add_assoc]
  exact add_le_add_left p _

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
variable (d : Degree L) {A B x y : L}

lemma diamond {a b c m : ℝ}
    (ha : d A = a) (hb : d B = b) (hc : d (A ⊔ B) = c) (hm : d (A ⊓ B) = m)
    (h : a - m = c - b) (lo : A ⊓ B ≤ x) (hi : x ≤ A) :
    d x - d (A ⊓ B) = d (x ⊔ B) - d B := by
  rw [hm,hb]
  have p := d.supermod x B
  have eq : x ⊓ B = A ⊓ B := (inf_le_inf_right _ hi).antisymm (le_inf lo inf_le_right)
  rw [hb,eq,hm] at p
  have q := d.supermod (x ⊔ B) A
  rw [ha,sup_inf_assoc_of_le _ hi, inf_comm B, sup_eq_left.mpr lo,
    sup_right_comm,sup_eq_right.mpr hi,hc,add_comm (c : EReal)] at q
  exact le_antisymm (shift p (by ring)) (shift q (by linarith))

end BoxPrice

open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
  [Measured C] [LengthComplete C]
variable {S : Stage M N C} {X Y : C} {s : Sheet S X} {R R' : RelA X Y}
variable {H : S.Horizons} {x : M.Probe s.slot} {d : S.Deg s.w s.E}

lemma ContainsCell.price (c : ContainsCell s R' R)
    (mi : s.inc.Monic) (hd : H.Here x d) (K : Sb Y) :
    d (s.inc.push (R.pull K)) - d (s.inc.push R.ker) =
      d (s.inc.push (R'.pull K)) - d (s.inc.push R'.ker) := by
  have eq (u) (hu : s.reg u) :
      d (s.inc.push u) = M.eval (s.g u) (M.square x) := H.agree hd hu
  have i : s.inc.push R.dom ⊓ s.inc.push R'.ker = s.inc.push R.ker := by
    rw [← mi.push_inf,c.inf]
  rw [← i,← c.exte,Mor.push_sup]
  refine BoxPrice.diamond d (eq _ c.small.hi) (eq _ c.large.lo)
    (by rw [← Mor.push_sup,c.sup]; exact eq _ c.large.hi)
    (by rw [i]; exact eq _ c.small.lo) ?_ ?_ (s.inc.push_mono (R.flip.push_le_range K))
  · have h := congrArg (fun z => M.eval z (M.square x)) c.sum
    unfold sumCell at h
    rw [M.sub_eval,M.sub_eval] at h
    exact h
  · rw [i]
    exact s.inc.push_mono (R.flip.mulVal_le_push K)

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
