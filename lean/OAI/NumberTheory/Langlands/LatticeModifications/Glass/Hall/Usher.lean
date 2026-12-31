module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Roster
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Trellis.Booking
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Hall.Returns

/-!
# Single-slot billing: the cheapest branch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Hall

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open scoped Classical
open Chorale Role Crystal

variable {v : Viewport U} {d : Day Z (Ax S)}
  {k : ℕ} {N : Plinth r.v k} {a : Badge}
  {z : Dance S} {h : Hall N v z}

variable (q : Charge Z) (slot : Z)
open Fare

def FareIssued (t : d.Turn) (a : Badge) (s : h.Roster d.reference)
    (price : ∀ i, h.Seat i → Singer.Pitch) (i)
    (groups : h.Crowd i) (g : h.Arch i → ℝ) :=
  (∀ j, g j ∈ q.gaps) ∧
  groups.Books (h.branch a i) ∧
  groups.Counts (fun j => teeth r a (t.ratio (g j)) i) ∧
  ∑ x ∈ groups.seats, ticket q slot (price i x) (g x.1) ≤
    (d.α * h.share t a i) *
      ∑ x ∈ (s.seats i).seats, minBill q slot (Fintype.card (Ax S)) (price i x)

/-- A calibrated crossing on one slot, seeking pre-selected
gaps and billing to one share per reference seat. -/
structure Receipt (t : d.Turn) (a : Badge) (s : h.Roster d.reference)
    (price : ∀ i, h.Seat i → Singer.Pitch) where
  groups : h.Room
  g (i) : h.Arch i → ℝ
  issued : ∀ᶠ i in U.f, FareIssued q slot t a s price i (groups i) (g i)

private lemma win {x n m l a t u : ℝ}
    (small : x ≤ n * (a*(m*l)))
    (opt : l*t = u) (ht : 0 ≤ t) :
    x*t ≤ n * (a*(m*u)) := by
  simpa [mul_assoc, opt] using mul_le_mul_of_nonneg_right small ht

lemma receipt (t : d.Turn) (lead : h.Admits h.lead) (ad : h.Admits a)
    (s : h.Roster d.reference) {price} (hp : s.Uniform price) :
    Nonempty (Receipt q slot t a s price) := by
  let D := Fintype.card (Ax S)
  suffices good : ∀ᶠ i in U.f, ∃ x : h.Crowd i × (h.Arch i → ℝ),
      FareIssued q slot t a s price i x.1 x.2 by
    have ne (i) : Nonempty (h.Crowd i) := ⟨s.seats i⟩
    obtain ⟨x, hx⟩ := U.eventually_exists.mp good
    exact ⟨fun i => (x i).1, fun i => (x i).2, hx⟩
  have small := eventually_all.mpr fun g : q.gaps =>
    spend lead ad t (q.good _ g.2)
  filter_upwards [hp, small] with i match' save
  have := h.branch_ne a i
  obtain ⟨p, agree, cover⟩ := match'
  choose g gap opt using fun j => Fare.choose q slot D (p j)
  obtain ⟨room, all, count, right⟩ :=
    cover (fun j => teeth r a (t.ratio (g j)) i)
  let bill j := ticket q slot (p j) (g j)
  let rate j := minBill q slot D (p j)
  obtain ⟨lane, book, size, sub, cheap⟩ :=
    Trellis.bookSmall (h.branch a i) all count (fun _ => le_rfl) bill
  refine ⟨(lane, g), gap, book, size, ?_⟩
  dsimp only
  rw [show ∑ x ∈ lane.seats, ticket q slot (price i x) (g x.1) =
        ∑ x ∈ lane.seats, bill x.1 from Finset.sum_congr rfl (fun x hx => by
          rw [right x (sub hx)]),
      show ∑ x ∈ (s.seats i).seats, minBill q slot D (price i x) =
        ∑ x ∈ (s.seats i).seats, rate x.1 from Finset.sum_congr rfl (fun x hx => by
          rw [agree x hx]),
      s.weigh]
  apply le_of_mul_le_mul_left _ (h.options_pos a i)
  rw [h.options_card, Finset.eq_univ_of_forall all] at cheap
  refine cheap.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact win (save ⟨_, gap j⟩) (opt j) (ticket_nonneg ..)

lemma house_of {R : h.Room} {c} (hc : 0 < c)
    (hr : ∀ᶠ i in U.f, (R i).Books (h.branch a i) ∧
      ∀ x ∈ (R i).localSet, ∀ j, ((R i).teeth x j).card ≤ teeth r a c i j) :
    House R a := by
  refine ⟨c, hc, ?_⟩
  filter_upwards [hr] with i hi
  obtain ⟨⟨b, hb⟩, h⟩ := hi
  refine ⟨⟨b, ?_⟩, h⟩
  ext x
  simp [aisle, hb]

lemma Receipt.house {q : Charge Z} {slot : Z} {t : d.Turn} (ad : h.Admits a)
    {s : h.Roster d.reference} {price}
    (rec' : Receipt q slot t a s price) :
    House rec'.groups a := by
  obtain ⟨_, pace⟩ := ad.rate
  let c := q.gaps.sup' q.ne t.ratio
  have pos : 0 < c := by
    obtain ⟨g, hg⟩ := q.ne
    exact (t.ratio_pos (q.good _ hg)).trans_le (Finset.le_sup' _ hg)
  apply house_of pos
  filter_upwards [rec'.issued] with i hr
  obtain ⟨good, book, size, -⟩ := hr
  exact ⟨book, fun x hx j => (size x hx j).le.trans
    (pace.teeth_mono (Finset.le_sup' _ (good x)) i j)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Hall
