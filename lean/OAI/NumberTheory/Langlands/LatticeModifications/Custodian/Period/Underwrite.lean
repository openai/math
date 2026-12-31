module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Marking
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.PaysFor
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Payment

/-!
# Underwrite markings at a finer epoch

To follow markings, suffices to show they are underwritten
(meet the live valuation) after passing to finer episodes,
e.g. the episodes that were used to create a marking.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

open Filter PIT Supply Author
open scoped Ac
open Pillar (Orchard Annual Button)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}
  {s : Station I} {h : Holders p} {O : Orchard σ}
  {q : Period s h O}

def Underwrites (q : Period s h O) (m : Marking h.gears) (a : O.Fee)
    (v : UFrame I) : Prop :=
  ∀ α, ∀ n : ℕ, 0 < n →
    O.Live (q.pigment α) ((n : ℝ)⁻¹ • a) →
    ∀ E, (∀ᶠ i in v.f, m n i α _ (E i)) →
      PaysFor (q.booklet.wallet v α) ((n : ℝ)⁻¹ • a) E
        (O.pay (q.pigment α) ((n : ℝ)⁻¹ • a))

variable {m : Marking h.gears} {a : O.Fee}

lemma Underwrites.roll {v : UFrame I} (D : v.Epoch)
    (g : ∀ᶠ i in v.f, q.Underwrites m a (D.inn i)) :
    q.Underwrites m a v :=
  fun α n p l E h => PaysFor.roll D <|
    (g.and (D.eventually_iff.mp h)).mono fun _ k => k.1 α n p l E k.2

lemma Underwrites.down {D D' : s.U.Epoch} (le : D ≤ D')
    (g : ∀ᶠ i in s.U.f, q.Underwrites m a (D'.inn i)) :
    ∀ᶠ i in s.U.f, q.Underwrites m a (D.inn i) := by
  filter_upwards [UFrame.Epoch.refine le, D.eventually_iff.mp D'.fixed, D.eventually_iff.mp g]
    with i r f g
  exact Underwrites.roll ⟨D'.inn, r _, f⟩ g

theorem Good.follows (g : q.Good) (v : O.Valid a)
    (u : ∀ᶠ i in s.U.f, q.Underwrites m a (q.year i)) : q.Follows m a := by
  obtain ⟨_, t⟩ := g.trusted
  filter_upwards [g.ae_room v, t, u] with i r t u α ok n p l E h
  exact (promising_iff (t.promising ok) (room_small (r α ok) p) l.weak).mp (u α n p l E h)

/-- A year redeems markings if the markings imply old eligibility
and correspond to full plates, even at prices which needn't be live. -/
def Redeems (q : Period s h O) (m : Marking h.gears) (a : O.Fee) (t : I) : Prop :=
  ∀ α, ∀ n : ℕ, 0 < n → ∀ {X : Wire h.gears} (E : Epic.Plate h.gears X),
    (∀ᶠ i in (q.year t).f, m n i α _ (E i)) →
    q.ok t α ∧
    ∃ F, (q.wallet t α).Full ((n : ℝ)⁻¹ • a) F ∧ Alike (q.year t) F E

lemma Good.redeems (g : q.Good) (v : O.Valid a) :
    ∀ᶠ t in s.U.f, q.Redeems (q.marking a) a t := by
  filter_upwards [g.printing.valid.sync, q.D.epoch.fixed, g.imprint.alignment, g.ae_room v]
    with t d f b r α n p X E h
  have ok : q.ok t α := by
    obtain ⟨i, d, h⟩ := (d.and h).exists
    exact ⟨h.1.subset.trans (by rw [d.badges]), h.1.face, h.1.slots⟩
  refine ⟨ok, _, Register.Printable.full (b α ok).2.1 (room_small (r α ok) p), ?_⟩
  filter_upwards [h, f] with i h f
  have e := h.2.symm
  change q.year i = q.year t at f
  rw [f] at e
  exact Same.iff_heq.mpr ⟨e.src, e.heq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
