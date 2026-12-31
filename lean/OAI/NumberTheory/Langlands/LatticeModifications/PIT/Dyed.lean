module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Emboss
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastVenue
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Dyed fees

Marks on actual fee paths; in particular the widths tend to their
limit, not just within a buffer. Produce ticket terms and cover
quotations on such marks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Topology

variable {I D : Type} {M : Machine I} {s : Station I} {x : Qty} {m : I → Marker}
  {Y : I → Tokens} {r : Region M}

/-- Spare mark on path. -/
structure Dyed (s : Station I) (x : Qty) (Y : I → Tokens) (m : I → Marker) : Prop
    extends Mark s x Y m where
  current : Tendsto (fun i => (Y i).width) s.U.f (𝓝 x)
  spare : RoleSpare s.U Y

theorem Term.OK.dyed {roles} {t : Term I D} (h : t.OK s roles)
    (a : s.Adjusted) (w : s.F.White t.tag.width) (k : Inked s m t.text) :
    Dyed s t.tag.width t.text m where
  white := w
  width := (Near.of_approaches a.pad h.approaches).congr_width (EventuallyEq.symm h.width)
  current := h.approaches.tendsto.congr' (EventuallyEq.symm h.width)
  marked := k.mono fun _ b => ⟨b.1,b.2.1.1⟩
  gate := k.mono fun _ b => b.2.2
  allowed := h.usage.toAllowed
  spare := h.usage.spare.roleSpare
  trim := a.trim _ h.usage.spare.roleSpare

/-- Collection of yearly tickets. -/
def tins (r : Region M) (Y : I → Tokens) (i : I) := ticket M i (r i) (Y i)

def roots (r : Region M) (Y : I → Tokens) (i : I) := (tins r Y i).root

namespace Dyed

theorem slip (h : Dyed s x Y m) (w : Wealth M) (b : BankZone s.U r) :
    ∀ᶠ i in s.U.f, (tins r Y i).Valid (Y i) ∧ (tins r Y i).Supported (r i) := by
  filter_upwards [b,h.width.le] with i b l
  exact ticket_spec (w i) b (h.white.nonneg.trans l)

theorem root (h : Dyed s x Y m) (a : s.Adjusted)
    (e : Auth s Y (tins r Y)) :
    Dyed s x (roots r Y) m ∧ OrdMark s x (roots r Y) m := by
  have ⟨o,t⟩ := e.root a h.toMark h.spare
  exact ⟨⟨o.toMark,h.current.congr' (e.mono fun _ v => v.principal.width.symm),t⟩,o⟩

variable {p : Lamps M} {P : Plate p}

theorem coverFee (h : Dyed s x Y m) (a : s.Adjusted) (w : Wealth M)
    (b : BankZone s.U r) (f : OrdFree s x P) :
    ∀ᶠ i in s.U.f, CoverFee (P i) (r i) (Y i) := by
  have g := h.slip w b
  have z := (h.root a (g.mono fun _ e => e.1)).2
  filter_upwards [f _ _ z,g] with i k ⟨_,l⟩
  exact ⟨k,l⟩

end Dyed

theorem Picks.transfer {U : UFrame I} {J X : I → Type} [∀ i, Nonempty (X i)]
    (sample : ∀ i, J i → X i) (P : ∀ i, X i → Prop)
    (h : ∀ a, Picks U sample a → ∀ᶠ i in U.f, P i (a i)) :
    ∀ᶠ i in U.f, ∀ j, P i (sample i j) := by
  let a i := Classical.epsilon fun x => (∃ j, sample i j = x) ∧ ¬ P i x
  by_contra v
  have n : ∀ᶠ i in U.f, ¬ ∀ j, P i (sample i j) := by
    exact (Ultrafilter.compl_mem_iff_notMem (f := U.ultra)
      (s := {i | ∀ j, P i (sample i j)})).mpr v
  have e : ∀ᶠ i in U.f, (∃ j, sample i j = a i) ∧ ¬ P i (a i) := by
    filter_upwards [n] with i g
    refine Classical.epsilon_spec (p := fun x => (∃ j, sample i j = x) ∧ ¬ P i x) ?_
    obtain ⟨j,l⟩ := not_forall.mp g
    exact ⟨_,⟨j,rfl⟩,l⟩
  obtain ⟨_,⟨_,q⟩,p⟩ := (e.and (h a (e.mono fun _ b => b.1))).exists
  exact q p

variable {roles : Roles I} {q : Sheet M.N D}

theorem Parcel.dyed (k : Parcel M s roles q) (b : Badge s q.box m)
    (a : s.Adjusted) (w : s.F.White q.tag.width)
    (t : Picks s.U q.box.words Y) :
    Dyed s q.tag.width Y m := by
  have v : (Term.mk Y q.tag).OK s roles := by
    refine ⟨⟨k.approaches,?_⟩,k.usage.mono ?_⟩
    · change ∀ᶠ i in s.U.f, (Y i).width = _
      filter_upwards [k.term,t] with i h e
      obtain ⟨j,eq⟩ := e
      rw [← eq]
      exact (h j).2
    · change ∀ᶠ i in s.U.f, Y i ⊆ _
      filter_upwards [t] with i e
      obtain ⟨j,eq⟩ := e
      rw [← eq]
      exact q.box.subset_use i j
  refine v.dyed a w (show Inked s m Y from ?_)
  filter_upwards [b,t] with i b e
  obtain ⟨j,eq⟩ := e
  rw [← eq]
  exact ⟨b.1 j,b.2⟩

theorem Parcel.coverFees {p : Lamps M} {P : Plate p}
    (k : Parcel M s roles q) (b : Badge s q.box m)
    (a : s.Adjusted) (w : s.F.White q.tag.width)
    (g : Wealth M) (br : BankZone s.U r) (f : OrdFree s q.tag.width P) :
    ∀ᶠ i in s.U.f, CoverFees (P i) (r i) (q.box i) :=
  Picks.transfer q.box.words (fun i => CoverFee (P i) (r i))
    fun _ t => (k.dyed b a w t).coverFee a g br f

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
