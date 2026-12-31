module

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.CategoryTheory.Langlands.WindowTensor

/-!
# Rectangles and rounds

The raw rectangle on the joint wire (`Station.rect`) is just the
standard merge on sigils. We use the following terminology to state
results on it:

* `Round`: a sequence of Vox in a fleet. Merely for bookkeeping.
* `Partition`: designate first and second slot on a word (`Badges`).
* `Slices`: a sequence of generic-fiber cuts.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

open scoped Ac

namespace Anchor

/-- Assign the slots `x,z` to the first and second factor. -/
structure Partition (x z : ℕ) (X Y A : Badges) : Prop where
  ne : x ≠ z
  cat : CatWords X Y A
  left : X.slots = {x}
  right : Y.slots = {z}

namespace Partition

variable {x z : ℕ} {X Y A : Badges}

lemma apart (h : Partition x z X Y A) : Disjoint X.slots Y.slots := by simp [h.left,h.right,h.ne]

lemma slots (h : Partition x z X Y A) : A.slots = {x,z} := by
  have : A.slots = X.slots ∪ Y.slots := by rw [← h.cat.eq]; exact Finset.image_union ..
  simp [this,h.left,h.right]

lemma symm (h : Partition x z X Y A) : Partition z x Y X A :=
  ⟨Ne.symm h.ne,h.cat.symm,h.right,h.left⟩

lemma at_left (h : Partition x z X Y A) : A.atSlot x = X := by
  ext b
  simp only [Badges.mem_atSlot,← h.cat.eq,Finset.mem_union]
  constructor
  · rintro ⟨hb|hb,rfl⟩
    · exact hb
    · have : b.slot ∈ Y.slots := Finset.mem_image_of_mem _ hb
      rw [h.right,Finset.mem_singleton] at this
      exact (h.ne this).elim
  · intro hb
    have : b.slot ∈ X.slots := Finset.mem_image_of_mem _ hb
    rw [h.left,Finset.mem_singleton] at this
    exact ⟨Or.inl hb,this⟩

lemma at_right (h : Partition x z X Y A) : A.atSlot z = Y := h.symm.at_left

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Anchor.partition (ne : x ≠ z) (slots : A.slots = {x,z}) :
    Partition x z (A.atSlot x) (A.atSlot z) A := by
  have aux {t} (ht : t ∈ A.slots) : (A.atSlot t).slots = {t} := by
    ext j
    simp only [Badges.slots,Finset.mem_image,Badges.mem_atSlot,Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨_,e⟩, rfl⟩
      exact e
    · rintro rfl
      obtain ⟨b,bA,e⟩ := Finset.mem_image.mp ht
      exact ⟨b,⟨bA,e⟩,e⟩
  refine ⟨ne,⟨?_,?_⟩,aux (by simp [slots]),aux (by simp [slots])⟩
  · simp only [Finset.disjoint_left,Badges.mem_atSlot]
    rintro _ ⟨_,rfl⟩ ⟨_,e⟩
    exact ne e
  · ext b
    simp only [Finset.mem_union,Badges.mem_atSlot,← and_or_left, and_iff_left_iff_imp]
    intro hb
    have : b.slot ∈ A.slots := Finset.mem_image_of_mem _ hb
    simpa [slots] using this

end Partition

end Anchor

variable {X Y A : Badges}

lemma CatWords.asZoom (h : CatWords X Y A) (k : Badge → ℕ) :
    CatWords (X.withZoom k) (Y.withZoom k) (A.withZoom k) :=
  ⟨Finset.disjoint_left.mpr fun _ hx hy => Finset.disjoint_left.mp h.disj
    (Badges.mem_withZoom.mp hx).1 (Badges.mem_withZoom.mp hy).1, by
    rw [← h.eq, Badges.union_withZoom]⟩

namespace Station
variable (r : Station I l y)
  {K : LabelKit} {R : RateAtlas K}

open Lab

/-- Badge merge at epoch i. -/
abbrev joinLab (R : RateAtlas K) (P : Reserve) (h : CatWords X Y A) (i : I) :
    Gate ((r.lab R P X i).prod (r.lab R P Y i)) (r.lab R P A i) :=
  stack.merge _ (h.asZoom (r.lens i).zoom)

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  (D : Vox R p C) (P : Reserve)

/-- Raw generic rectangle in the joint wire. -/
def rect (h : CatWords X Y A) (i : I)
    (u : Sb (gen C (r.bundle D P X i))) (v : Sb (gen C (r.bundle D P Y i))) :
    Sb (gen C (r.bundle D P A i)) :=
  D.weave.act (r.joinLab R P h i) (D.weave.mul u v)

end Station

namespace Fleet

open CategoryTheory.Langlands

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}

structure Round (f : Fleet R p) (I : Type) where
  C : I → Ac.{0}
  [abel : ∀ i, Abel (C i)]
  [tau : ∀ i, TauDepth (C i)]
  [measured : ∀ i, Measured (C i)]
  [complete : ∀ i, LengthComplete (C i)]
  [loc : ∀ i, LocalCore (C i)]
  [sem : ∀ i, SemTensor (C i)]
  [tail : ∀ i, TailTensor (C i)]
  [star : ∀ i, StarTensor (C i)]
  [window : ∀ i, WindowTensor (C i)]
  D : ∀ i, Vox R p (C i)
  has : ∀ i, f.has (D i)

attribute [instance] Round.abel Round.tau Round.measured Round.complete Round.loc
  Round.sem Round.tail Round.star Round.window

namespace Round
variable {f : Fleet R p} (T : f.Round I)

def of {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    (D : ∀ i, Vox R p (C i)) (h : ∀ i, f.has (D i)) : f.Round I where
  C := C
  D := D
  has := h

def reindex {J : Type} (g : J → I) : f.Round J :=
  of (C:=fun j => T.C (g j)) (fun j => T.D (g j)) fun j => T.has (g j)

variable (r : Station I l y)

abbrev cap (A : Badges) := r.capsule T.D (f.gears S.chassis) ⊤ A

abbrev Valid (U : UFrame I) (A : Badges) := (T.cap r A).Valid U

abbrev Slices (A : Badges) :=
  ∀ i, Sb (gen _ ((T.cap r A).bundle i))

/-- Sequence of raw rectangles; no rank or capture assumptions. -/
def rect (h : CatWords X Y A) (u : T.Slices r X) (v : T.Slices r Y) : T.Slices r A :=
  fun i => r.rect (T.D i) ⊤ h i (u i) (v i)

lemma cap_unit (A : Badges) (i) :
    (T.cap r A).unit i = r.unit (f.gears S.chassis) A i :=
  Reserve.top_unit ..

lemma cap_mass (A : Badges) (i) :
    (T.cap r A).mass i = r.mass A i * (r.s i).weight A :=
  congrArg (· * _) (Reserve.top_mass ..)

end Round

end Fleet

end OAI.NumberTheory.Langlands.LatticeModifications
