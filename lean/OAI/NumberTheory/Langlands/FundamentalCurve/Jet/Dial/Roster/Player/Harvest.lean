module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player.Reach
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pair
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.DialAdd
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Packages
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player.Pulse

/-!
# Globalizing reach; rank exactness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

open Filter Topology

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B B' : Box L} {w : ℝ} {C : R.Bundle} {Y : C.Cut}

namespace Player

open CategoryTheory.Langlands

variable (h : r.Player C Y)
include h

local notation "S₀" => r.S B w
local notation "T" => C.tensor (r.S B w)
local notation "col" => AF.sub (tLeft C.gen)
local notation "J" => r.arrayJet B w C Y

variable [LengthComplete R.G]
local notation "m" => (C.rank - rk Y)

omit [LengthComplete R.G] in
private lemma out {x} (le : B' ≤ B) :
    (C.gen ◁ₐ r.restrict B B' w).push (J ⊔ col x) =
      r.arrayJet B' w C Y ⊔ col ((r.restrict B B' w).push x) := by
  rw [Mor.push_sup,h.jet_res le,
    ← Sb.top_tensor,Sb.push_tensor,Mor.aid_push,Sb.top_tensor]

section
variable {D E : Box L} (g : Fuse.Pair B D E)
include g

omit [LengthComplete R.G] in
private lemma add_rank (w) :
    (r.S B w).rank = (r.S D w).rank + (r.S E w).rank := by
  rw [h.ready.rank B w,h.ready.rank D w,h.ready.rank E w,g.mass,mul_add]

private lemma earn {x} (s : r.Splits B w x) :
    h.account ((r.restrict B D w).push x) + h.account ((r.restrict B E w).push x) ≤
      h.account x := by
  have k : ((tLeft C.gen).map (r.restrict B D w)).ker ⊓
      ((tLeft C.gen).map (r.restrict B E w)).ker = ⊥ := by
    have a := tLeft_exact C.gen
    rw [← a.sub_ker, ← a.sub_ker, ← a.sub_inf, h.ready.ker_disjoint g, AF.sub_bot]
  have pack := Packing.of_ker (Mor.gap_gc _) (Mor.gap_gc _) k
    (Sb.rk_bot _) (Sb.rk_bot _) (Sb.rk_bot _)
  have tot A : rk (⊤ : (C.tensor (r.S A w)).Cut) = C.rank * (r.S A w).rank :=
    (Sb.rk_top _).trans (R.rank_tensor ..)
  unfold account
  rw [add_add_add_comm, ← mul_add, ← h.ready.rk_add g s]
  refine add_le_add ?_ le_rfl
  simp only [gap, top_inf_eq, tot]
  rw [h.add_rank g w,mul_add, sub_add_sub_comm]
  exact sub_le_sub_left (pack (h.out g.left).le (h.out g.right).le) _

end

variable [HaveTapeDepth] [Excess R]
variable {U : ∀ w, (r.S B w).Cut} (su : r.Stable B U) (vu : (r.S B w).Visible (U w))
include su vu

lemma return_rate {ε : ℝ} (pos : 0 < ε) :
    (m - ε) * (S₀).rank ≤ Real.exp ε * h.account (U w) := by
  obtain ⟨c,hc,ok⟩ := h.clear pos
  refine Fuse.bisect (p := fun A => ∀ V, r.Stable A V → (r.S A w).Visible (V w) →
    (m - ε) * (r.S A w).rank ≤ Real.exp ε * h.account (V w))
    (lt_min pos hc) ?_ ?_ B U su vu
  · intro A small V sv vv
    obtain ⟨a,b⟩ := lt_min_iff.mp small
    exact h.reach sv vv hc (fun _ e => ok _ (e.trans_le b.le)) a.le
  · intro A D E g l r' V sv vv
    rw [h.add_rank g w,mul_add]
    refine le_trans (add_le_add
      (l _ (h.ready.restrict_stable g.left sv) (vv.push _ _))
      (r' _ (h.ready.restrict_stable g.right sv) (vv.push _ _))) ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h.earn g (sv.splits w)) (Real.exp_pos ε).le

lemma return_full : m * (S₀).rank ≤ h.account (U w) := by
  have f : Continuous (fun ε => (m - ε) * (S₀).rank) := by fun_prop
  have g : Continuous (fun ε => Real.exp ε * h.account (U w)) := by fun_prop
  simpa only [sub_zero, Real.exp_zero, one_mul] using le_of_tendsto_of_tendsto
    (f.continuousWithinAt (x := 0) (s := Set.Ioi 0)) g.continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun _ => h.return_rate su vu)

lemma stable_rank : rk (J ⊓ col (U w)) = rk Y * rk (U w) := by
  have tot : rk (⊤ : (T).Cut) = C.rank * (S₀).rank :=
    (Sb.rk_top _).trans (R.rank_tensor ..)
  have u : rk (col (U w)) = C.rank * rk (U w) := by
    exact ((len R.G).rk_monic ((tLeft_exact C.gen).map_monic (U w).incl_monic)).trans
      (R.rank_tensor _ _)
  apply le_antisymm (h.balance _)
  have k := rk_sup_add_rk_inf J (col (U w))
  rw [h.jet_rank B w,u] at k
  have d := h.return_full su vu
  rw [account,gap,top_inf_eq,tot] at d
  linarith only [k,d]

end Player

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
