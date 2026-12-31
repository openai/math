module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Gentle
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Tender transitions

Year *currency* sees an iso (already known vacancy).
For a common additional advance, also have transition between
the advanced words.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bursary

open Supply PIT Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M}
variable {s : Station I} {y : Qty} {m : I → Marker} {A B D Y : I → Tokens}
variable {f : Coins M D} {g : Coins M Y}

abbrev Coined (s : Station I) (f : Coins M D) :=
  ∀ᶠ i in s.U.f, Mint M i (D i) (f i)

theorem Tender.floater (t : Tender s D) (c : Coined s f) : Floater s f :=
  ⟨t.allowed,t.width,c⟩

theorem Gentle.vacancy [OpenWater] (h : Gentle s y m A) (b : Aboard s p)
    (t : Tender s D) (fit : Fits s A m D) (f : Coins M D) (c : Coined s f) :
    Small s p m (fun i => (kick p (f i) (A i)).ker.obj) ∧
    Small s p m (fun i => (kick p (f i) (A i)).range.quot) := by
  obtain ⟨_,_,e,k⟩ := h.test b.toAdjusted
  exact b.sail.vacant _ (t.floater c) _ _ _ _ e k fit

structure LoanHop (s : Station I) (y : Qty) (m : I → Marker)
    (A B : I → Tokens) (f : Coins M D) : Prop where
  left : Gentle s y m A
  right : Gentle s y m B
  fits : Fits s A m D
  join : ∀ᶠ i in s.U.f, A i ∪ D i = B i
  coin : Coined s f
  tender : Tender s D

theorem Gentle.hop (h : Gentle s y m A) (t : Tender s D)
    (k : Fits s A m D) (c : Coined s f) : LoanHop s y m A (fun i => A i ∪ D i) f :=
  ⟨h,h.union t k,k,.of_forall fun _ => rfl,c,t⟩

namespace LoanHop

theorem mono (u : LoanHop s y m A B f) :
    ∀ᶠ i in s.U.f, A i ⊆ B i := by
  filter_upwards [u.join] with i e
  rw [← e]
  exact Finset.subset_union_left

theorem need (u : LoanHop s y m A B f) :
    ∀ᶠ i in s.U.f, Bursary.need y B i ≤ Bursary.need y A i := by
  filter_upwards [u.join,u.fits.disj,u.tender.width.le] with i e d k
  rw [Bursary.need,Bursary.need,← e, Tokens.width_union d]
  exact sub_le_sub_left (le_add_of_nonneg_right k) _

theorem add (u : LoanHop s y m A B f) (t : Tender s Y) (b : Fits s B m Y) :
    LoanHop s y m (fun i => A i ∪ Y i) (fun i => B i ∪ Y i) f := by
  have a : Fits s A m Y :=
    ⟨(b.disj.and u.mono).mono (fun _ h => h.1.mono_left h.2),b.before⟩
  refine ⟨u.left.union t a,u.right.union t b,
    ⟨?_,u.fits.before⟩,?_,u.coin,u.tender⟩
  · filter_upwards [b.disj,u.join,u.fits.disj] with i k e l
    rw [← e] at k
    exact Finset.disjoint_union_left.mpr ⟨l,(Finset.disjoint_union_left.mp k).2.symm⟩
  · filter_upwards [u.join] with i e
    rw [← e,Finset.union_assoc,Finset.union_assoc, Finset.union_comm (Y i) (D i)]

end LoanHop

end OAI.NumberTheory.Langlands.LatticeModifications.Bursary
