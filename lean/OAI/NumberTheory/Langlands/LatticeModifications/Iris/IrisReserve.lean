module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Call
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Comparing two payloads through a locker

To handle an arbitrary term-choice, one can pick a fresh proxy to
represent its width, avoiding its entire (pre-final-marker) locker.
To compare the choice with the proxy it suffices to be able to adjoin
spare payloads of width zero.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open Supply PIT Filter

variable {I : Type} {s : Station I} {x : Qty} {V A B G : I → Tokens}

abbrev SpareWord (s : Station I) :=
  Usage s.U s.K s.F (fun _ => Set.univ)

/-- Packet with prescribed width avoiding a reservation. -/
structure Stored (s : Station I) (x : Qty) (V A : I → Tokens) : Prop
    extends Payload s x A where
  avoid : ∀ᶠ i in s.U.f, Disjoint (A i) (V i)

/-- Extend within a stored width. -/
structure Adds (s : Station I) (V A F : I → Tokens) : Prop where
  use : SpareWord s F
  zero : ∀ᶠ i in s.U.f, (F i).width = 0
  disjoint : ∀ᶠ i in s.U.f, Disjoint (A i) (F i)
  avoid : ∀ᶠ i in s.U.f, Disjoint (F i) (V i)

lemma Stored.extend {F} (a : Stored s x V A) (f : Adds s V A F) :
    Stored s x V (fun i => A i ∪ F i) where
  white := a.white
  usage := a.usage.union f.use
  approaches := a.approaches.congr ((f.disjoint.and f.zero).mono fun i h => by
    dsimp only
    rw [Tokens.width_union h.1, h.2, add_zero])
  avoid := (a.avoid.and f.avoid).mono fun _ => Finset.disjoint_union_left.mpr

lemma Payload.clone (a : Payload s x A) (hs : WellStocked s.U s.K s.F)
    (g : SpareWord s G) :
    ∃ B : I → Tokens, Stored s x G B ∧
      (∀ᶠ i in s.U.f, (B i).Plain) ∧ (∀ᶠ i in s.U.f, (B i).width = (A i).width) := by
  obtain ⟨l, h⟩ := hs.has_heading
  obtain ⟨b, j, d, after⟩ :=
    h.leading.fresh ManyRoles.univ.has g.spare.batchSpare g.valid
  have nn := a.approaches.le.mono fun _ hi => a.white.nonneg.trans hi
  obtain ⟨w, p⟩ := d.bar (Wallet.const h.leading.growing (Face.supports_zero _))
    (h.leading.wallet a.usage.valid a.approaches)
    (.of_forall fun _ => le_rfl) nn
  refine ⟨_, ⟨⟨a.white, w, a.approaches.congr ?_⟩, ?_⟩, ?_, ?_⟩
  · exact p.mono fun _ hi => (hi.2.trans (sub_zero _)).symm
  · exact (after.and p).mono fun _ hi => hi.1.disjoint.symm.mono_left hi.2.1
  · exact .of_forall fun _ => Lane.bar_steps.plain
  · exact p.mono fun _ hi => hi.2.trans (sub_zero _)

private lemma Payload.minus (a : Payload s x A) (hs : WellStocked s.U s.K s.F)
    (g : SpareWord s G) :
    ∃ C : I → Tokens, SpareWord s C ∧
      (∀ᶠ i in s.U.f, Disjoint (G i) (C i)) ∧
      ∀ᶠ i in s.U.f, (C i).width = -(A i).width := by
  obtain ⟨l, h⟩ := hs.has_heading
  obtain ⟨b, j, d, after⟩ :=
    h.leading.fresh ManyRoles.univ.has g.spare.batchSpare g.valid
  have t := h.leading.wallet a.usage.valid a.approaches
  have neg : Wallet s.U s.F l (fun i => -(A i).width) := {
    current := t.current.mono fun _ hi => hi.neg
    grid := t.grid.mono fun _ hi r => (hi r).neg
    bound := t.bound.mono fun _ hi r => by simpa only [Pi.neg_apply, abs_neg] using hi r
  }
  obtain ⟨w, p⟩ := d.ammo neg
  exact ⟨_, w, (after.and p).mono fun _ hi => hi.1.disjoint.mono_right hi.2.1,
    p.mono fun _ hi => hi.2.2⟩

lemma Stored.agree {Z : Sort*} (φ : (I → Tokens) → Z)
    (stock : WellStocked s.U s.K s.F) (v : SpareWord s V)
    (add : ∀ {X}, Stored s x V X → ∀ {F}, Adds s V X F →
      φ X = φ (fun i => X i ∪ F i))
    (a : Stored s x V A) (b : Stored s x V B)
    (width : ∀ᶠ i in s.U.f, (A i).width = (B i).width) :
    φ A = φ B := by
  have pair : ∀ {Y Z}, Stored s x V Y → Stored s x V Z →
      (∀ᶠ i in s.U.f, (Y i).width = (Z i).width) →
      (∀ᶠ i in s.U.f, Disjoint (Y i) (Z i)) → φ Y = φ Z := by
    intro Y Z y z ew ed
    obtain ⟨C, u, d, w⟩ := y.toPayload.minus stock (v.union (y.usage.union z.usage))
    simp only [Finset.disjoint_union_left] at d
    have left : Adds s V Y (fun i => Z i ∪ C i) := {
      use := z.usage.union u
      zero := by
        filter_upwards [ew, d, w] with i ei di wi
        rw [Tokens.width_union di.2.2, wi, ei, add_neg_cancel]
      disjoint := (ed.and d).mono fun _ h =>
        Finset.disjoint_union_right.mpr ⟨h.1, h.2.2.1⟩
      avoid := (z.avoid.and d).mono fun _ h =>
        Finset.disjoint_union_left.mpr ⟨h.1, h.2.1.symm⟩
    }
    have right : Adds s V Z (fun i => Y i ∪ C i) := {
      use := y.usage.union u
      zero := by
        filter_upwards [d, w] with i di wi
        rw [Tokens.width_union di.2.1, wi, add_neg_cancel]
      disjoint := (ed.and d).mono fun _ h =>
        Finset.disjoint_union_right.mpr ⟨h.1.symm, h.2.2.2⟩
      avoid := (y.avoid.and d).mono fun _ h =>
        Finset.disjoint_union_left.mpr ⟨h.1, h.2.1.symm⟩
    }
    rw [add y left, add z right]
    apply congrArg φ
    funext i
    rw [←Finset.union_assoc, ←Finset.union_assoc, Finset.union_comm (Y i)]
  obtain ⟨C, c, _, w⟩ := a.toPayload.clone stock (v.union (a.usage.union b.usage))
  have d := c.avoid
  simp only [Finset.disjoint_union_right] at d
  have c' : Stored s x V C := ⟨c.toPayload, d.mono fun _ h => h.1⟩
  exact (pair c' a w (d.mono fun _ h => h.2.1)).symm.trans
    (pair c' b ((w.and width).mono fun _ h => h.1.trans h.2) (d.mono fun _ h => h.2.2))

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
