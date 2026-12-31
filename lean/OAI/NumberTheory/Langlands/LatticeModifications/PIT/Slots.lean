module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Squeeze
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Projection onto slots

A station restricted to fewer slots has the same kit and moves, but tests on
a smaller face. We record projections of marked words, widths, and markers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Ac

variable {I : Type}

/-- Restrict the face, retaining station knobs. -/
def Station.onSlots (s : Station I) (S : Finset ℕ) : Station I :=
  {s with F := s.F.onSlots S}

def Qty.onSlots (x : Qty) (S : Finset ℕ) : Qty :=
  fun c => if c.1 ∈ S then x c else 0

/-- Ordinary marks of any given width have bounded unit-rank. -/
def Station.MarkBounded (s : Station I) (M : Machine I) : Prop :=
  ∀ x, ∃ C : ℝ, ∀ A m, OrdMark s x A m → ∀ᶠ i in s.U.f,
    (M.bench i).rank (M.V i (A i)) / s.unit m i ≤ C

/-- Hypotheses on knobs for slot projection. -/
structure Station.Slotted (s : Station I) : Prop where
  pad : 0 ≤ s.pad
  trim {A B} : s.trim A → (∀ i, B i ⊆ A i) → s.trim B
  steps {x Y} : Steps s x Y → ∀ᶠ i in s.U.f, (Y i).Steps

namespace Slots

def words (A : I → Tokens) (S : Finset ℕ) : I → Tokens :=
  fun i => (A i).onSlots S

def markers (m : I → Marker) (S : Finset ℕ) : I → Marker :=
  fun i => (m i).onSlots S

variable {F : Face} {A B : Tokens} {x y : Qty} {S T : Finset ℕ}

theorem subset (A : Tokens) (S) : A.onSlots S ⊆ A :=
  Finset.filter_subset _ _

theorem width (A : Tokens) (S) : (A.onSlots S).width = Qty.onSlots A.width S :=
  funext (Tokens.width_onSlots A S)

theorem add (x y : Qty) (S) : Qty.onSlots (x+y) S = x.onSlots S + y.onSlots S := by
  ext c
  simp only [Qty.onSlots, Pi.add_apply]
  split <;> simp

theorem nsmul (x : Qty) (S) (n : ℕ) : Qty.onSlots (n • x) S = n • x.onSlots S := by
  ext c
  simp only [Qty.onSlots, Pi.smul_apply]
  split <;> simp

theorem supports (p : F.supports x) (S) : (F.onSlots S).supports (x.onSlots S) := by
  intro c hc
  unfold Qty.onSlots
  split
  · rename_i h; exact p c fun l => hc (Face.mem_onSlots.mpr ⟨l,h⟩)
  · rfl

theorem self (p : (F.onSlots S).supports x) : x.onSlots S = x := by
  ext c
  unfold Qty.onSlots
  split
  · rfl
  · rename_i h; exact (p c fun l => h (Face.mem_onSlots.mp l).2).symm

theorem zero (p : (F.onSlots S).supports x) (h : Disjoint S T) : x.onSlots T = 0 := by
  ext c
  unfold Qty.onSlots
  split
  · rename_i g; exact p c fun l => Finset.disjoint_left.mp h (Face.mem_onSlots.mp l).2 g
  · rfl

theorem mono (p : x ≤ y) (S) : x.onSlots S ≤ y.onSlots S := by
  intro c
  unfold Qty.onSlots
  split
  · exact p c
  · exact le_rfl

theorem white (p : F.White x) (S) : (F.onSlots S).White (x.onSlots S) where
  supports := supports p.supports S
  nonneg c := by unfold Qty.onSlots; split; exact p.nonneg c; exact le_rfl
  positive r hr := by
    rw [Face.slots_onSlots] at hr
    obtain ⟨k,hk⟩ := p.positive r (Finset.mem_inter.mp hr).1
    exact ⟨k, by simpa [Qty.onSlots,(Finset.mem_inter.mp hr).2]⟩

theorem fits (p : A.Fits F) (S) : (A.onSlots S).Fits (F.onSlots S) := by
  constructor
  · intro t ht
    rw [Face.slots_onSlots]
    exact Finset.mem_inter.mpr ⟨p.1 _ (subset _ _ ht), (Tokens.mem_onSlots.mp ht).2⟩
  · intro t ht k l e
    exact Face.mem_onSlots.mpr ⟨p.2 _ (subset _ _ ht) k l e,(Tokens.mem_onSlots.mp ht).2⟩

theorem mark {K : Kit} {m : Marker} (p : K.Marked A m) (S) :
    K.Marked (A.onSlots S) (m.onSlots S) := by
  constructor
  · rw [Marker.word_onSlots]
    exact Finset.filter_subset_filter _ p.subset
  · rw [Marker.word_onSlots]
    refine p.before.mono ?_ (subset _ _)
    intro t ht
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨a,c⟩ := Tokens.mem_onSlots.mp a
    exact Finset.mem_sdiff.mpr ⟨a,fun l => b (Tokens.mem_onSlots.mpr ⟨l,c⟩)⟩

theorem union (A B : Tokens) (S) :
    Tokens.onSlots (A ∪ B) S = A.onSlots S ∪ B.onSlots S :=
  Finset.filter_union ..

end Slots

open Slots

variable {s : Station I} {x : Qty} {A Y : I → Tokens} {m : I → Marker}

theorem Near.words (z : Near s (fun i => (A i).width) x) (k : 0 ≤ s.pad) (S) :
    Near (s.onSlots S) (fun i => (words A S i).width) (x.onSlots S) where
  supports := Slots.supports z.supports _
  current := z.current.mono fun i hi => by dsimp [Slots.words]; rw [width]; exact Slots.supports hi _
  le := z.le.mono fun i hi => by dsimp [Slots.words]; rw [width]; exact mono hi _
  upper c ε he := (z.upper c ε he).mono fun i hi => by
    dsimp [Slots.words]
    rw [width]
    unfold Qty.onSlots
    split
    · exact hi
    · exact add_nonneg (add_nonneg le_rfl k) he.le

theorem Mark.onSlots (z : Mark s x A m) (k : s.Slotted) (S) :
    Mark (s.onSlots S) (x.onSlots S) (words A S) (markers m S) where
  white := Slots.white z.white _
  width := z.width.words k.pad _
  allowed := ⟨z.allowed.valid.mono fun i hi => Finset.Subset.trans (subset _ _) hi,
    z.allowed.fits.mono fun _ hi => fits hi _⟩
  marked := z.marked.mono fun i hi => ⟨mark hi.1 _, by
    change (m i).slots ∩ _ = (s.F.onSlots S).slots
    rw [Face.slots_onSlots,hi.2]⟩
  gate := z.gate.mono fun _ hi hk => hi (hk.mono (Face.onSlots_subset ..))
  trim := k.trim z.trim fun _ => subset _ _

theorem OrdMark.onSlots (z : OrdMark s x A m) (k : s.Slotted) (S) :
    OrdMark (s.onSlots S) (x.onSlots S) (words A S) (markers m S) :=
  ⟨z.toMark.onSlots k S, z.plain.mono fun _ hi _ ht => hi _ (subset _ _ ht)⟩

theorem Fits.onSlots (z : Fits s A m Y) (S) :
    Fits (s.onSlots S) (words A S) (markers m S) Y where
  disj := z.disj.mono fun _ hi => hi.mono_left (subset _ _)
  before := z.before.mono fun i hi => hi.mono (Finset.Subset.refl _) (by
    unfold markers
    rw [Marker.word_onSlots]
    exact subset _ _)

theorem StepWidth.of_onSlots {S} (z : StepWidth (s.onSlots S) x) : StepWidth s x :=
  ⟨z.1.mono (Face.onSlots_subset ..), z.2⟩

theorem Slots.stays {F : Face} {S} {B : Tokens} (p : B.Steps)
    (q : (F.onSlots S).supports B.width) : B.onSlots S = B := by
  refine Finset.Subset.antisymm (subset B S) ?_
  intro t ht
  obtain ⟨k,e⟩ := p t ht
  have mp (n) : 0 < mesh n := inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have z : 0 < B.width (t.slot,k) := by
    refine Finset.sum_pos' ?_ ⟨t,ht,?_⟩
    · intro r hr
      obtain ⟨_,a⟩ := p r hr
      simp only [Token.width,a]
      split_ifs <;> first | exact le_rfl | exact (mp _).le
    · simpa [Token.width,e] using mp t.addr.n
  have : (t.slot,k) ∈ F.onSlots S := by
    by_contra h
    exact z.ne' (q _ h)
  exact Tokens.mem_onSlots.mpr ⟨ht,(Face.mem_onSlots.mp this).2⟩

theorem Steps.stays {S} (z : Steps s x Y) (k : s.Slotted)
    (p : StepWidth (s.onSlots S) x) : ∀ᶠ i in s.U.f, (Y i).onSlots S = Y i := by
  filter_upwards [k.steps z,z.width] with i hi he
  exact Slots.stays hi (he.symm ▸ p.1)

theorem Steps.onSlots {S} (z : Steps s x Y) (k : s.Slotted)
    (p : StepWidth (s.onSlots S) x) : Steps (s.onSlots S) x Y :=
  ⟨⟨z.allowed.valid, (z.allowed.fits.and (z.stays k p)).mono fun _ h =>
      h.2 ▸ fits h.1 S⟩, z.terms, z.trim, z.width⟩

theorem Block.onSlots {S n} {Z : Fin n → I → Tokens} (z : Block s x Z) (k : s.Slotted)
    (p : StepWidth (s.onSlots S) x) : Block (s.onSlots S) x Z :=
  ⟨fun j => (z.steps j).onSlots k p,z.disj⟩

/-- Decomposition of a station face into disjoint slot regions. -/
structure Bisects (s : Station I) (S T : Finset ℕ) : Prop where
  disjoint : Disjoint S T
  cover : s.F.slots ⊆ S ∪ T

variable {S T : Finset ℕ}

theorem Bisects.symm (b : Bisects s S T) : Bisects s T S :=
  ⟨b.disjoint.symm, Finset.union_comm S T ▸ b.cover⟩

theorem Slots.disjoint (B : Tokens) (h : Disjoint S T) :
    Disjoint (B.onSlots S) (B.onSlots T) :=
  Finset.disjoint_left.mpr fun _ a b =>
    Finset.disjoint_left.mp h (Tokens.mem_onSlots.mp a).2 (Tokens.mem_onSlots.mp b).2

theorem Slots.cover {B : Tokens} (h : ∀ t ∈ B, t.slot ∈ S ∪ T) :
    B.onSlots S ∪ B.onSlots T = B := by
  refine Finset.Subset.antisymm (Finset.union_subset (subset _ _) (subset _ _)) ?_
  intro t ht
  exact Finset.mem_union.mpr ((Finset.mem_union.mp (h t ht)).imp
    (fun hk => Tokens.mem_onSlots.mpr ⟨ht,hk⟩) (fun hk => Tokens.mem_onSlots.mpr ⟨ht,hk⟩))

theorem Bisects.union (b : Bisects s S T) {B : Tokens} (h : B.Fits s.F) :
    B.onSlots S ∪ B.onSlots T = B := Slots.cover fun t ht => b.cover (h.1 t ht)

theorem Mark.unit_split (z : Mark s x A m) (b : Bisects s S T) : ∀ᶠ i in s.U.f,
    s.unit m i =
      (s.onSlots S).unit (markers m S) i * (s.onSlots T).unit (markers m T) i := by
  filter_upwards [z.allowed.fits,z.marked] with i hi hm
  simp only [Station.unit, Station.onSlots, Scale.unit, markers, Marker.word_onSlots]
  rw [← Finset.prod_union (Slots.disjoint _ b.disjoint), b.union (hi.mono hm.1.subset)]

theorem Slots.empty {B : Tokens} (e : B.onSlots S = B) (h : Disjoint S T) :
    B.onSlots T = ∅ := by
  have d := Slots.disjoint B h
  rw [e] at d
  exact Finset.eq_empty_iff_forall_notMem.mpr fun _ ht =>
    Finset.disjoint_left.mp d (subset _ _ ht) ht

/-- Drop the trim knob for rank tests. -/
def Station.wild (s : Station I) : Station I :=
  {s with trim := fun _ => True}

theorem OrdMark.wild (z : OrdMark s x A m) : OrdMark s.wild x A m :=
  ⟨⟨z.white,⟨z.width.supports,z.width.current,z.width.le,z.width.upper⟩,
    z.allowed,z.marked,z.gate,trivial⟩,z.plain⟩

theorem Station.MarkBounded.of_wild {M : Machine I} (z : s.wild.MarkBounded M) :
    s.MarkBounded M := by
  intro x
  obtain ⟨c,h⟩ := z x
  exact ⟨c,fun _ _ p => h _ _ p.wild⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
