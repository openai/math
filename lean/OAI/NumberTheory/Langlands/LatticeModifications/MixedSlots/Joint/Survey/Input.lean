module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Piece.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Piece
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Bouquet
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Slots and offset masks for local rays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Joint

open LocalRank PressureRoots Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {w : Piece l} {a : Trial w}


/-- The trial plus bouquet inputs. By default use the actual slot sets for
indexing. Allow equal slot sets to ease transport in the proof. -/
structure Survey (a : Trial w) where
  bouquet (b : w.B) : Bouquet (a.r b)
  slots (b : w.B) : Finset ℕ := (w.badges b).slots
  slot_eq (b) : slots b = (w.badges b).slots := by intro; rfl

namespace Survey

open FieldSetup _root_.MeasureTheory

variable (D : Survey a)

abbrev Slots (b) := ↥(D.slots b)

def index (b) : D.Slots b ≃ w.Slots b :=
  Equiv.subtypeEquivRight (by rw [D.slot_eq b]; simp only [iff_self, implies_true])

abbrev bunch {b} (k : D.Slots b) := (D.bouquet b).slot k

abbrev Slot := Σ b, D.Slots b
abbrev Centers := ∀ k : D.Slot, Fin (D.bunch k.2).count
abbrev Offsets := D.Slot → Offset S.n F

/-- A mask on the space parametrizing the archimedean patches. -/
abbrev Mask := D.Centers → Set D.Offsets

/-- The entire patch product. -/
def ambient : D.Mask :=
  fun c => Set.univ.pi fun k => (D.bunch k.2).mask (c k)

abbrev vol : Measure D.Offsets :=
  Measure.pi (fun _ => Offset.Haar S.n F S.b)

structure Valid (m : D.Mask) : Prop where
  sub : m ≤ D.ambient
  null (c) : D.vol (frontier (m c)) = 0

def area (m : D.Mask) : ℝ :=
  ∑ c, D.vol.real (m c)

abbrev Pegs (b) := ((w.key b).setup S).Pegboard (D.slots b)
abbrev Peg := Σ b, D.Pegs b
abbrev Vec := D.Peg → ℝ

def block (d : D.Vec) (b) : D.Pegs b → ℝ := fun i => d ⟨b,i⟩
def slot (d : D.Vec) {b} (k : D.Slots b) : ((w.key b).setup S).clock.Osc → ℝ :=
  Function.curry (D.block d b) k

def z : D.Vec := fun i => (D.bunch i.2.1).z i.2.2

def simplex (m : D.Mask) (j : ℝ) : ℝ :=
  w.sigma * D.area m * simplexVol D.z j

/-- A product box at absolute depth vector d, restricted to the joint mask.
One can also require pinned fastest offsets for lower bounds. -/
def domain (m : D.Mask) (d : D.Vec) (pin : Bool) (i) : Set (a.Pose i) :=
  {x | ∃ c, ∃ g ∈ m c, ∀ b,
    (x b).Inside (a.r b).x ((a.r b).micro i) (w.badges b) ∧
    ∀ k : D.Slots b,
      let p := (x b).pair (D.index b k)
      (∃ y ∈ (D.bunch k).root i (c ⟨b,k⟩),
        p ∈ y.shell (D.slot d k) ∧ y.addr (g ⟨b,k⟩) = p.label) ∧
      (pin → (x b).offset (D.bunch k).lead = 1)}

def Ready : Prop := ∀ b, (D.bouquet b).Ready a.U (w.badges b)

variable {D} {m m' : D.Mask} {d d' : D.Vec} {pin pin' : Bool} {i : a.I}

lemma Ready.bunch (h : D.Ready) {b} (k : D.Slots b) :
    (D.bunch k).Ready a.U (w.badges b) :=
  h b _ (D.index b k).2

lemma Ready.pos (h : D.Ready) (j) : 0 < D.z j :=
  (h.bunch j.2.1).depths.pos _

lemma area_nonneg (m : D.Mask) : 0 ≤ D.area m :=
  Finset.sum_nonneg fun _ _ => measureReal_nonneg

lemma domain_mono (hm : m ≤ m') (hd : d' ≤ d) (hp : pin' → pin) :
    D.domain m d pin i ⊆ D.domain m' d' pin' i := by
  rintro x ⟨c,g,mem,h⟩
  refine ⟨c,g,hm c mem,fun b => ⟨(h b).1,fun k => ?_⟩⟩
  obtain ⟨⟨y,r,s,e⟩,p⟩ := (h b).2 k
  exact ⟨⟨y,r,y.antitone_shell (fun _ => hd _) s,e⟩,p ∘ hp⟩

lemma domain_sup :
    D.domain (m ⊔ m') d pin i =
      D.domain m d pin i ∪ D.domain m' d pin i := by
  apply Set.Subset.antisymm _ (Set.union_subset
    (domain_mono le_sup_left le_rfl id)
    (domain_mono le_sup_right le_rfl id))
  rintro x ⟨c,g,h|h,b⟩
  · exact Or.inl ⟨c,g,h,b⟩
  exact Or.inr ⟨c,g,h,b⟩

lemma domain_ambient {t : ℝ} {x} :
    x ∈ D.domain D.ambient (t • D.z) pin i ↔
      ∀ b, x b ∈ (D.bouquet b).domain (w.badges b) t pin i := by
  constructor
  · rintro ⟨c,g,mem,h⟩ b
    refine ⟨(h b).1,fun k => ?_⟩
    obtain ⟨k,rfl⟩ := (D.index b).surjective k
    obtain ⟨⟨y,r,s,e⟩,p⟩ := (h b).2 k
    exact ⟨⟨c ⟨b,k⟩,y,r,s,_,mem ⟨b,k⟩ trivial,e⟩,p⟩
  intro h
  choose c y r s e using fun k : D.Slot => ((h k.1).2 (D.index _ k.2)).1
  choose g mem e using e
  exact ⟨c,g,fun k _ => mem k,fun b => ⟨(h b).1,fun k =>
    ⟨⟨y ⟨b,k⟩,r ⟨b,k⟩,s ⟨b,k⟩,e ⟨b,k⟩⟩,((h b).2 (D.index b k)).2⟩⟩⟩

end Survey
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Joint
