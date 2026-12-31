module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Anchor
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier
public import OAI.NumberTheory.Langlands.UFrame.Sky

/-!
# Domain of anchors for pressure

Index the exhaustion by naturals. Through some fixed positive depth,
the lattices must come from a finite list of fixed centers (both readings).
`Home` = anchored poses in some tier, with offsets inside cubes.
`Abroad` removes just the anchoring restriction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Tags.String

open _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]
  {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]
  {n : ℕ} {E : Type} [Finite E] {P : Profile n E}
  {D : Tags P (WittVector p (unitBall K)) (Frame p K)}

def Anchored (x : D.String) (d : ℝ) (t : ℕ) : Prop :=
  (∀ i, (x.lat i).Anchored d t) ∧ (∀ i, (x.aux i).Anchored d t)

lemma Anchored.mono {x : D.String} {d d' : ℝ} {t t'} (h : x.Anchored d t)
    (hd : d' ≤ d) (ht : t ≤ t') : x.Anchored d' t' :=
  ⟨fun _ => (h.1 _).mono hd ht, fun _ => (h.2 _).mono hd ht⟩

end Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

namespace FieldSetup.Scope.Quake.Pair
variable {q : l.Quake}

def Anchored (x : q.Pair) (d : ℝ) (t : ℕ) : Prop :=
  ∀ s, (x.string s).Anchored d t

lemma Anchored.mono {x : q.Pair} {d d' : ℝ} {t t'} (h : x.Anchored d t)
    (hd : d' ≤ d) (ht : t ≤ t') : x.Anchored d' t' :=
  fun _ => (h _).mono hd ht

end FieldSetup.Scope.Quake.Pair

variable {y : ℕ → S.QuakeShape}

namespace Venue.Pose
variable {v : Venue l y} {Z Z' : Finset ℕ}

def Anchored (x : v.Pose Z) (d : ℝ) (t : ℕ) : Prop :=
  ∀ z, (x.pair z).Anchored d t

variable {x : v.Pose Z} {d d' : ℝ} {t t' : ℕ}

lemma Anchored.mono (h : x.Anchored d t) (hd : d' ≤ d) (ht : t ≤ t') :
    x.Anchored d' t' :=
  fun _ => (h _).mono hd ht

lemma Anchored.restrict (h : x.Anchored d t) (s : Z' ⊆ Z) :
    (x.restrict s).Anchored d t :=
  fun _ => h _

def Moored (x : v.Pose Z) (t : ℕ) : Prop :=
  x.Anchored ((t:ℝ)+1)⁻¹ t

lemma Moored.mono (h : x.Moored t) (ht : t ≤ t') : x.Moored t' :=
  Anchored.mono h (by gcongr) ht

lemma Moored.restrict (h : x.Moored t) (s : Z' ⊆ Z) :
    (x.restrict s).Moored t :=
  Anchored.restrict h s
end Venue.Pose

namespace Station

variable {I : Type*} (r : Station I l y) (U : UFrame I) (A : Badges)

/-- Allowed and moored at tier `n`. -/
def Quay (n : ℕ) (i : I) (x : r.poses A i) : Prop :=
  r.Allows A n i x ∧ x.Moored n

def Home : Set (U.Sky (r.poses A)) :=
  ⋃ n, U.sees {x | r.Quay A n x.1 x.2}

def Abroad : Set (U.Sky (r.poses A)) :=
  ⋃ n, U.sees {x | r.Allows A n x.1 x.2}

lemma isOpen_home : IsOpen (r.Home U A) :=
  isOpen_iUnion fun _ => (U.isClopen_sees _).isOpen

lemma isOpen_abroad : IsOpen (r.Abroad U A) :=
  isOpen_iUnion fun _ => (U.isClopen_sees _).isOpen

lemma home_subset_abroad : r.Home U A ⊆ r.Abroad U A :=
  Set.iUnion_mono fun _ => U.sees_mono fun _ h => h.1

variable {r U A} {n m : ℕ}

lemma Quay.mono {i} {x} (h : r.Quay A n i x) (hle : n ≤ m) : r.Quay A m i x :=
  ⟨h.1.mono hle, h.2.mono hle⟩

open Filter
lemma mem_home {x} : x ∈ r.Home U A ↔ ∃ n, ∀ᶠ z in x.f, r.Quay A n z.1 z.2 :=
  Set.mem_iUnion

lemma mem_abroad {x} : x ∈ r.Abroad U A ↔ ∃ n, ∀ᶠ z in x.f, r.Allows A n z.1 z.2 :=
  Set.mem_iUnion

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
