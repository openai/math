module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.CanIssue.FullBase
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pose.Implant
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Tax.Identity
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.CoreAPI

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

/-!
# Extending a pair of gauged grids to one ledger

Works with tax the identity on S. Wires and kernels are passive (in S);
"active" means after realization F to E. Take grid requests (`Pose`) on
venues `x` and `y`. In particular each grid label specifies a slot: an
index in the hall together with a new gauge at that index, i.e., a passive
wire X and an active isomorphism α from it to the hall's canonical wire.

Require these requests good, and paired (`Pose.Paired`). In particular:
for slots of the two grids with gauges α, β on X, Y, given canonical
contact kernel K (for a mask), we have a lift to X ⊗ Y. "Lift" here
means a subobject whose realization goes to the realization of K under
changing gauges, in the following sense (`Swivel`): for **any** two
storage moves with disjoint image regions, move α by the first and β by
the second, and act by these two active isomorphisms together. (We can
also talk about lifts merely active: starting at a subobject of F(X ⊗ Y),
not necessarily coming from a passive subobject.)

Assuming `CanIssue` at the requested prices, the API gives a full ledger:
the two lists of slots occur there, every canonical slot occurs too,
and it's valid — including passive lifts for ordinary **and paid**
kernels with credit at the same bank. In particular there is **no** separate
premise of existence of lifts mixing new gauges with canonical wires.
More generally, we can take a nonempty finite list of such paired requests
and obtain a single ledger accommodating them all. Pairing is not required
*across* these requests.

Here "accommodating" refers to the statement about slots: this API
doesn't itself assert that specified kernels in paired requests match
ledger kernels. See also `Pose/Implant` for working with implanted
poses, and `CanIssue/FullBase` for premises (including bank and price conditions).

Strategy:

* (`Issue`, `Pile`) Keep all canonical slots and add these requested slots.
  (Thus for the paid venue `u` just use canonical slots.) Since we're adding
  only finitely many, there is a tiny support common to all these gauges.
  Thus upon shrinking the pocket we can take these lists as mints. Also every
  original booth still works, so coverage persists: the observation functors
  at new slots are just those of the corresponding canonical slots.

* (`Issue`) We need passive lifts also for one canonical and one added
  slot. Treat e.g. canonical x-slots versus one fixed added y-slot.

  First, for x-indices of the request, we have **active** lifts here:
  by storage patching (`Swivel.right`) a lift when changing both gauges
  yields a lift for the y gauge change alone.

  `Eligibility` (`mix_all`): we can now use `passivity`, yielding passive lifts for all x-indices.
  Besides a descent given by `Latch`, this step uses detection: given
  a seed-object automorphism in the x hall, if it preserves kernels
  upon observation at the x-grid (all masks, for our fixed y-index), then
  it does at all x-indices. This is supplied by `DetectAPI`, using
  price projection of the x-grid, control of views at this price, and
  goodness of the original deal.

  For paid kernels (to lift at canonical u-slots versus added y-slots),
  pull back ordinary lifts along the passive arrows in the `slip` hypothesis.

* (`Eligibility`, `Mix.both`) This also yields passive lifts for any two added slots,
  even across requests. Think of the square with corners 00, 01, 10, 11
  according as we use the canonical (0) or added (1) slots.
  We now have lifts at 10 and 01. Thus also swivel transport from
  01 to 10 (via 00). The intermediate kernel obtained when changing
  the first gauge is also passive, by `Latch`. But this is a lift
  at 11.

  (`Issue`, `Pool.lifts`) Likewise using an intermediate kernel, we can transport
  credit one gauge change at a time by `Duel`. Taking masses unchanged
  completes the ledger.

`FullAPI.of_detection` (in `Issue`) discharges this API subject to
`DetectAPI`.
-/

section
variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
  {x : Venue.{1} d r} {s : Pocketlet T r}

def Mint.HasStandard (X : Mint (.id S) (s.shrink x)) : Prop :=
  ∀ i, ∃ j, Eq (α := Slot (.id S) x)
    ⟨i,x.hall.wire i,IsoA.refl _⟩ ⟨X.idx j,X.wire j,X.twist j⟩

lemma Mint.HasStandard.surjective {X : Mint (.id S) (s.shrink x)} (h : X.HasStandard) :
    Function.Surjective X.idx := by
  intro i
  obtain ⟨j,e⟩ := h i
  exact ⟨j,congrArg Slot.idx e.symm⟩

end

structure FullAPI : Prop where
  series :
    ∀ {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S] [Abel E] [Measured E]
      {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
      {x y u : Venue.{1} d r} {M : Type} [GeneralizedBooleanAlgebra M]
      {Dx : Deal x.hall y.hall M} {Du : Deal y.hall u.hall M} {bank : Bank S}
      {ι : Type} [Finite ι] [Nonempty ι]
      {p : ι → Pose (.id S) x} {q : ι → Pose (.id S) y}
      {k : ∀ i, Imprint (p i).wire (q i).wire M},
    (∀ i, CanIssue x y u Dx Du bank (p i).price (q i).price) →
    (∀ i, (p i).Good) → (∀ i, (q i).Good) → (∀ i, (p i).Paired (q i) (k i) Dx) →
    ∃ (s : Pocketlet T r) (l : Ledger.{1,1} (.id S) s x y u M),
      Eq (α := Bank S) l.bank bank ∧ l.Valid Dx Du ∧
      (∀ i, (p i).Implanted l.X) ∧ (∀ i, (q i).Implanted l.Y) ∧
      l.X.HasStandard ∧ l.Y.HasStandard ∧ l.U.HasStandard

lemma FullAPI.issue (self : FullAPI)
    {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S] [Abel E] [Measured E]
    {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {x y u : Venue.{1} d r} {M : Type} [GeneralizedBooleanAlgebra M]
    {Dx : Deal x.hall y.hall M} {Du : Deal y.hall u.hall M} {bank : Bank S}
    {p : Pose (.id S) x} {q : Pose (.id S) y} {k : Imprint p.wire q.wire M} :
    CanIssue x y u Dx Du bank p.price q.price →
    p.Good → q.Good → p.Paired q k Dx →
    ∃ (s : Pocketlet T r) (l : Ledger.{1,1} (.id S) s x y u M),
      Eq (α := Bank S) l.bank bank ∧ l.Valid Dx Du ∧ p.Implanted l.X ∧ q.Implanted l.Y ∧
      Function.Surjective l.X.idx ∧ Function.Surjective l.Y.idx ∧ Function.Surjective l.U.idx := by
  intro can hp hq pair
  obtain ⟨s,l,hb,v,i,j,h⟩ := self.series (p := fun _ : Unit => p) (q := fun _ => q)
    (fun _ => can) (fun _ => hp) (fun _ => hq) (fun _ => pair)
  exact ⟨s,l,hb,v,i (),j (),h.1.surjective,h.2.1.surjective,h.2.2.surjective⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
