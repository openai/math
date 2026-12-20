/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Route.Canal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}

variable {M E : Type} {f : M → I}

structure Lines (q : Sweep k I) (f : M → I) (E : Type) where
  low : E → M
  high : E → M
  atEdge (e : E) : q.Canal (f (low e)) (f (high e))
  local_p (e) : (atEdge e).p.num ≼ 1
  compatible (e g) : (atEdge e).p = (atEdge g).p → low e ≠ high g ∧
    (low e = low g ∨ high e = high g → (atEdge e).n = (atEdge g).n)
  distinct : Function.Injective fun e => ((atEdge e).p,(atEdge e).n,low e,high e)

namespace Lines
open Finset

variable (n : q.Lines f E)

abbrev p (e) := (n.atEdge e).p
def towns [Fintype E] := univ.image n.p

theorem stop [Fintype E] (t) (m : t ∈ n.towns) :
    t ∈ k.roof.pays ∧ t.num ≼ 1 := by
  obtain ⟨e,-,rfl⟩ := mem_image.mp m
  exact ⟨(k.pays_iff _).mpr ⟨(n.atEdge e).lit.has,fun r => r.not_small (n.local_p e)⟩,
    n.local_p e⟩

def owner := Sum.elim n.low n.high
def other := Sum.elim n.high n.low
def town := Sum.elim n.p n.p

def change : E ⊕ E → ℝˢ → ℝˢ :=
  Sum.elim (fun e x => x / (n.atEdge e).ratio) (fun e x => (n.atEdge e).ratio * x)

theorem increasing (i) : StrictMono (n.change i) := by
  rcases i with e|e
  · exact fun _ _ h => (div_lt_div_iff_of_pos_right (n.atEdge e).pos).mpr h
  · exact fun _ _ h => mul_lt_mul_of_pos_left h (n.atEdge e).pos

private theorem same_ratio {e g} (h : n.p e = n.p g)
    (b : n.low e = n.low g ∨ n.high e = n.high g) :
    (n.atEdge e).ratio = (n.atEdge g).ratio := by
  unfold Canal.ratio
  rw [(n.compatible _ _ h).2 b, show (n.atEdge e).p = _ from h]

private theorem unique {e g} (h : n.p e = n.p g)
    (hl : n.low e = n.low g) (hh : n.high e = n.high g) : e = g :=
  n.distinct (Prod.ext h (Prod.ext ((n.compatible _ _ h).2 (.inl hl)) (Prod.ext hl hh)))

private theorem partners {i j} (ne : i ≠ j)
    (t : n.town i = n.town j) (o : n.owner i = n.owner j) :
    n.change i = n.change j ∧ n.other i ≠ n.other j := by
  rcases i with e|e <;> rcases j with g|g
  · refine ⟨?_,fun h => ne (congrArg _ (n.unique t o h))⟩
    simp only [change,Sum.elim_inl,n.same_ratio t (.inl o)]
  · exact ((n.compatible e g t).1 o).elim
  · exact ((n.compatible g e t.symm).1 o.symm).elim
  · refine ⟨?_,fun h => ne (congrArg _ (n.unique t h o))⟩
    simp only [change,Sum.elim_inr,n.same_ratio t (.inr o)]

def left (i) := n.change i (q.s (f (n.other i))).a
def right (i) := n.change i (q.s (f (n.other i))).b

private theorem packing {G : Scale} {D : Type}
    (l r : D → ℝˢ) (lt : ∀ i, l i < r i)
    (g : ℝˢ → G.R) (m : Monotone g) (low : ∀ x, 0 ≤ g x)
    (s : Finset D) (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i ≤ l j ∨ r j ≤ l i)
    (B : G.R) (nonneg : 0 ≤ B) (hi : ∀ i ∈ s, g (r i) ≤ B) :
    ∑ i ∈ s, (g (r i) - g (l i)) ≤ B := by
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simpa only [h,sum_empty]
    obtain ⟨j,hj,max⟩ := exists_max_image s r h
    have smaller := ih _ (erase_ssubset hj) (fun _ a _ b =>
      apart _ (mem_erase.mp a).2 _ (mem_erase.mp b).2) _ (low (l j)) (fun i a => by
        obtain ⟨ne,b⟩ := mem_erase.mp a
        apply m
        exact (apart _ b _ hj ne).resolve_right (not_le.mpr ((lt i).trans_le (max _ b))))
    rw [← add_sum_erase _ _ hj]
    exact (add_le_add le_rfl smaller).trans (by rw [sub_add_cancel]; exact hi _ hj)

variable [Soundness] [Fintype M] [Fintype E]
variable (u : q.Run)
variable (inj : Function.Injective (fun i => q.group (f i)))

def portion (i) :=
  let a := f (n.owner i)
  q.α a * (u.pot a (n.town i) (n.right i) - u.pot a (n.town i) (n.left i))

include inj

private theorem receipt :
    ∑ e, (n.portion u (.inl e) + n.portion u (.inr e)) ≤
      ∑ a, q.α (f a) * ∑ t ∈ n.towns, u.fund (f a) t := by
  let h i := (n.owner i,n.town i)
  have maps (i) (_ : i ∈ univ) : h i ∈ univ ×ˢ n.towns := by
    refine mem_product.mpr ⟨mem_univ _,?_⟩
    rcases i with e|e <;> exact mem_image_of_mem n.p (mem_univ e)
  rw [sum_add_distrib,← Fintype.sum_sum_type,← sum_fiberwise_of_maps_to maps,sum_product]
  focus_sum
  intro a
  focus_sum +ae
  intro t m
  have l : k.Lit t := by
    obtain ⟨e,-,rfl⟩ := mem_image.mp m
    exact (n.atEdge e).lit
  let s := univ.filter fun i => h i = (a,t)
  have key (i) (hi : i ∈ s) : n.owner i = a ∧ n.town i = t :=
    Prod.mk.inj (mem_filter.mp hi).2
  have apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → n.right i ≤ n.left j ∨ n.right j ≤ n.left i := by
    intro i mi j mj ne
    obtain ⟨e,d⟩ := n.partners ne ((key i mi).2.trans (key j mj).2.symm)
      ((key i mi).1.trans (key j mj).1.symm)
    unfold left right
    rw [e]
    exact (q.apart (inj.ne d)).imp (fun h => (n.increasing j).monotone h)
      (fun h => (n.increasing j).monotone h)
  have pk := packing n.left n.right (fun i => n.increasing i (Slot.lt _)) _
    (u.pot_mono l (f a)) (fun x => (u.pot_bounds l _ x).1) s apart _
    (u.fund_nonneg (f a) t) (fun i _ => (u.pot_bounds l _ _).2)
  apply le_trans _ (mul_le_mul_of_nonneg_left pk (by xrtrop only [q.α_ok (f a)]))
  rw [mul_sum]
  apply sum_le_sum
  intro i mi
  unfold portion
  rw [(key i mi).1,(key i mi).2]

omit inj

variable (d : I → q.game.D)
variable (A : ∀ a, q.Template (f a))

def value (r : E → z.G.R) :=
  ∑ e, (n.atEdge e).value (A _) (A _) (r e)

def rent :=
  ∑ e, (n.atEdge e).rent u d (A _) (A _)

include inj

theorem ship [Tight] (pd : u.Paid)
    {r : E → z.G.R} (valid : ∀ e, q.r (f (n.low e)) ≤ r e ∧ q.r (f (n.high e)) ≤ r e) :
    n.value A r ≤ₐ[k.g.v]
      ((∑ a, q.α (f a) * ∑ t ∈ n.towns, u.fund (f a) t) + n.rent u d A).val := by
  have first :
      n.value A r ≤ₐ[k.g.v]
        ((∑ e, (n.portion u (.inl e) + n.portion u (.inr e))) + n.rent u d A).val := by
    unfold value rent
    vfocus_sum
    intro e
    exact (n.atEdge e).ship u d (A _) (A _) pd (inj.ne (n.compatible e e rfl).1)
      (valid e).1 (valid e).2
  xrtrop only [first,n.receipt u inj]

end Lines

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
