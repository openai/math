module

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert

/-!
# Single-slot reading at a lot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open FieldSetup
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

/-- All badges use this single slot. -/
structure Pose (q : l.Quake) where
  pair : q.Pair
  offset : Badge → Offset S.n F

variable {q : l.Quake} {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}

namespace Pose

/-- Requiring label and offsets retained. No box/contact. -/
structure Mark {q' : l.Quake} (L : Pose q) (M : Pose q') : Prop where
  label : L.pair.label = M.pair.label
  offset : L.offset = M.offset

abbrev pick (P : v.Pose Z) (slot : ℕ) (h : slot ∈ Z) : Pose (v.quake slot) :=
  ⟨P.pair ⟨slot, h⟩, P.offset⟩

def site (P : Pose q) (s : Schedule S.clock) (b : Badge) : q.Site (s.side b.col) :=
  (P.pair.site (s.side b.col)).offset (P.offset b)

end Pose

/-- One word at one speed. -/
structure Lot (S : FieldSetup F) where
  A : Badges
  x : Badge → Chip
  lens : MicroLens
  s : Schedule S.clock
  P : Reserve

namespace Lot

variable (L : Lot S)

abbrev word := L.A.withZoom L.lens.zoom

abbrev dose := L.P.mass L.A L.lens.micro * L.s.weight L.A

lemma dose_pos : 0 < L.dose := by unfold dose; positivity

/-- Eligibility (for the slot interpolation bound). -/
structure Has (n : ℕ) (P : Pose q) : Prop where
  tier : P.pair.Tier n
  inside : ∀ b ∈ L.A, P.offset b ∈ (S.chartAt (L.x b).style).cube ((L.x b).side (L.lens.micro b))

lemma has_pick (n : ℕ) (P : v.Pose Z) (j : ℕ) (hj : j ∈ Z)
    (ht : P.Tier n) (hi : P.Inside L.x L.lens.micro L.A) : L.Has n (Pose.pick P j hj) :=
  ⟨ht _, hi⟩

variable {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}]

abbrev wire (D : Vox R p C) := D.wire (S.chassis.cloth R L.x L.lens.layer L.P L.word)

/-- The generic sample, with one quake slot for all badges. -/
def cut (D : Vox R p C) (P : Pose q) : Sb (gen C (L.wire D)) :=
  D.weave.tuck (f := S.chassis.brocade R L.x L.lens.layer L.P) (fun i =>
    D.chip (h := S.chassis) (m := L.lens.layer i) (L.x i.1) (L.P.bits i.1)
      ((P.site L.s i.1).songs (L.s.color i.1.col) (L.lens.layer i))
      (L.s.score i.1)) L.word

lemma cut_pick (D : Vox R p C) (P : v.Pose Z) (j : ℕ) (hj : j ∈ Z)
    (ha : ∀ b ∈ L.A, b.slot = j) :
    L.cut D (Pose.pick P j hj) =
      D.panelCut L.x L.lens.layer L.P L.s P L.word := by
  unfold cut Vox.panelCut
  refine D.weave.tuck_congr _ _ _ (fun i hi => ?_)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
  specialize ha b hb
  subst j
  rw [D.signalCut_eq _ _ _ _ _ _ hj]
  rfl

end Lot

variable {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}]

/-- At station index. -/
abbrev visit {I : Type*} (r : Station I l y) (A : Badges) (res : Reserve) (i : I) : Lot S :=
  ⟨A, r.x, r.lens i, r.s i, res⟩

lemma cut_visit {I : Type*} (r : Station I l y) (A : Badges) (res : Reserve)
    (D : Vox R p C) (i : I) (P : r.poses A i)
    (j : ℕ) (hj : j ∈ A.slots) (ha : ∀ b ∈ A, b.slot = j) :
    (visit r A res i).cut D (Pose.pick P j hj) = r.cut D res A i P :=
  (visit r A res i).cut_pick D P j hj ha

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
