module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.LooseSeed

/-!
# Making both full-inventory visitors into Lines

`Supplies` will be provided by Age.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp

open DG _root_.CategoryTheory Supply PIT Emission Bonus FullTest
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {F : Face} {c : Seal.Mode} {D₀ : Tale.Dress f U F c}
  (g : Pattern D₀)

local notation "P" => port g
local notation "M" => Bonus.Port.M P
local notation "Y" => g.gauge.ink

structure Supplies (s : ℕ → ℕ) : Prop where
  pair π : (stock P π).Arsenal s → PairLL P s π
  enlarge {e : (P).Extension} (cert : e.Certified) (z : (P).Sibling c e)
      {i j} (d : (P).Old i j) :
    ∃ b : (P).Edge i j, b.shoot = d.shoot ∧ z.arrow b = (P).due c d

variable {g} {s : ℕ → ℕ} (u : Supplies g s)
  {π : (I → Tokens) → Prop} (a : (stock (port g) π).Arsenal s)
  {e : (port g).Extension} (cert : e.Certified) {z : (port g).Sibling c e}

namespace Supplies

include u a in
lemma boundedL (p : (stock P π).PacketL) (j) (h : (rollL P π).live j p) :
    ∃ N, ∀ᶠ i in U.f, ((M).bench i).rank ((M).value (stamp g p.val j).box i) ≤ N := by
  obtain ⟨N,t⟩ := (u.pair _ a).pair.fit _ _ h
  refine ⟨N,t.mono ?_⟩
  intro i k
  let x := (M).value (stamp g p.val j).box i
  change len _ (f.tight.bind.eye.eval x) ≤ N at k
  erw [Bench.Eye.len_eval,f.tight.fits.one,one_mul] at k
  exact k

include u a in
lemma bounded (p : (stock P π).Packet) (j) (h : (roll P π).live j p) :
    ∃ N, ∀ᶠ i in U.f, ((M).bench i).rank ((M).value (stamp g p.val j).box i) ≤ N := by
  rw [← (u.pair _ a).pair.restrict] at h
  exact u.boundedL a (FullTest.Stock.wider p) j h

/-- A strict packet. -/
@[implicit_reducible]
def strict (w : (P).Monitor s Y π z) (p : (stock P π).Packet) : Line g where
  toPoint := WhFull.wide w p
  edge d h k := by
    obtain ⟨b,t,eq⟩ := u.enlarge cert z d
    rw [← eq, ← t]
    exact w.frame.naturality b p h k
  bound := u.bounded a p
  seat_live _ _ h := h

/-- A loose packet. -/
@[implicit_reducible]
def loose (w : WhFull.LooseWatch P Y s π z) (p : (stock P π).PacketL) : Line g where
  toPoint := WhFull.wider w p
  edge d h k := by
    obtain ⟨b,t,eq⟩ := u.enlarge cert z d
    rw [← eq, ← t]
    exact w.frame.naturality b p h k
  bound := u.boundedL a p
  seat_live _ _ h := h

end Supplies

/-- A strict packet automatically lives at W at any White width. -/
theorem strict_live (p : (stock P π).Packet) (h : F.White p.val.tag.width) :
    (roll P π).live (root g) p := by
  change F.White (0 + 0 + _)
  simpa only [zero_add] using h

include u a in
/-- A loose packet automatically lives at W at any strictly positive width. -/
theorem Supplies.loose_live (p : (stock P π).PacketL)
    (h : ∀ j ∈ F, 0 < p.val.tag.width j) :
    (rollL P π).live (root g) p := by
  refine (u.pair _ a).inside ((P).inclL.obj (root g)) p ?_
  change ∀ j ∈ F, 0 < (0 + p.val.tag.width) j
  simpa only [zero_add]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp
