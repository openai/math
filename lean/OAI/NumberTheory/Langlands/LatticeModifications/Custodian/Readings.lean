module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Printing
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Sunpay

/-!
# Reading pages from the deck
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac Topology

variable {I : Type} {s : Station I} {A B C : I → Tokens} {m : I → Marker} {x : Qty}

lemma PlainPage.ofOrd (p : OrdMark s x A m) : PlainPage s A where
  toAllowed := p.allowed
  plain := p.plain
  supports := p.width.current
  slots := by
    filter_upwards [p.marked, p.allowed.fits] with i g f
    exact (marked_pay_slots g.1 g.2 f).trans g.2

lemma PlainPage.ofSteps (w : s.F.White x) (p : Steps s x A) : PlainPage s A where
  toAllowed := p.allowed
  plain := p.terms.mono fun _ => And.left
  supports := p.width.mono fun _ e => e.symm ▸ w.supports
  slots := by
    filter_upwards [p.terms, p.allowed.fits, p.width] with i g f e
    apply Finset.Subset.antisymm
    · rw [Tokens.pay_slots]
      exact Finset.image_subset_iff.mpr (fun t h => f.1 t h)
    · intro r hr
      rw [slots_pos]
      obtain ⟨k, hk⟩ := w.positive r hr
      rw [←e] at hk
      exact ⟨k, hk.trans_le (g.1.lower _)⟩

namespace Printing

variable {M : Machine I} {p : Lamps M} {h : Holders p}
  {b : Books h.gears} {D : Deck s.U} {c : I → Vacuum.RateCard}
  (P : Printing s D c b)
include P

lemma sub (a : PlainPage s A) :
    ∀ᶠ i in s.U.f, A i ⊆ (D.kit i).tokens := by
  filter_upwards [a.valid, P.kit] with i va e
  exact e ▸ va

lemma print_OK (a : PlainPage s A) :
    ∀ᶠ i in s.U.f, payOK s.F (D.tray i) (A i).pay := by
  filter_upwards [a.plain, a.fits, a.supports, P.sub a, a.slots] with i pl f g sub slots
  exact ⟨pl.badges (P.valid.tray_names i) sub, pl.face f g, slots⟩

lemma pageReads (a : PlainPage s A) :
    ∀ᶠ t in s.U.f, Reads b (D.epoch.inn t) A (A t).pay := by
  have w : ∀ᶠ i in s.U.f, M.V i (A i) = (b i).v (A i).pay := by
    filter_upwards [P.sub a, a.plain, P.written] with i sub pl w using w.page sub pl
  filter_upwards [(P.valid.freeze (P.sub a)).comp Tokens.pay,
    D.epoch.eventually_iff.mp w] with i f w
  exact ⟨f, (f.and w).mono fun _ ⟨e, h⟩ => e ▸ h⟩

lemma reads_mul (a : PlainPage s A) (b' : PlainPage s B) (c' : PlainPage s C)
    (cat : ∀ᶠ i in s.U.f, CatWords (A i) (B i) (C i)) :
    ∀ᶠ t in s.U.f, ReadsMul b (D.epoch.inn t) A B C (A t).pay (B t).pay (C t).pay := by
  filter_upwards [P.pageReads a, P.pageReads b', P.pageReads c',
    D.epoch.eventually_iff.mp (cat.and ((P.sub c').and (c'.plain.and P.written)))]
    with t r s' u e
  filter_upwards [r.paid, s'.paid, u.paid, e] with i ea eb ec h
  rw [←ea, ←eb, ←ec]
  exact h.2.2.2.book_mul h.1 h.2.1 h.2.2.1


lemma citedRate (b' : PlainPage s A)
    (ma : ∀ᶠ i in s.U.f, (s.K i).Marked (A i) (m i) ∧ (m i).slots = s.F.slots) :
    ∀ᶠ i in s.U.f, (c i).unit (A i).pay = s.unit m i := by
  filter_upwards [ma, P.sorted, P.scale, P.print_OK b', P.kit, P.sub b']
    with i g sorted scale paid e sub
  rw [e] at g
  refine (sorted.marked g.1 paid.subset (paid.slots.trans g.2.symm)).trans ?_
  refine Finset.prod_congr rfl fun t h => ?_
  have mem := sub (g.1.subset h)
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp h
  exact (scale _ mem ((m i).name n) (m i).low rfl).symm

lemma claims : Printing.Claims b s D c where
  page a := (P.print_OK a).and (P.pageReads a)
  mul := P.reads_mul
  width a h := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact P.valid.pay ((P.sub a).and a.plain) i (tendsto_pi_nhds.mp h i)
  rate a := P.citedRate (PlainPage.ofOrd a) a.marked
  slow a b' f := by
    filter_upwards [a.marked, b'.fits, f.before, P.kit] with i g k h e
    rw [e] at g h
    intro y z
    obtain ⟨x, hx, eu, le⟩ := lags_pay (T := D.tray i) g.1 g.2 k h y z
    exact ⟨x, hx, eu.symm, le⟩

end Printing


end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
