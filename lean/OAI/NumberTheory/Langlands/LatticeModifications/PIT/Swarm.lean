module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterRise

/-!
# Swarms

Aggregate of marked terms; total marker-unit-weighted mass bounded.
The marker can vary by term, including low markers. Tests on swarms
will not require that their ambient cost in lamps remain bounded;
e.g., binder lamps on assembled families.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I}

variable (s : Station I)

/-- Regularity skeleton, width metadata. -/
structure Shoal (x : Qty) (b : Batch M.N) : Prop where
  width : ∃ y, Near s y x ∧
    ∀ᶠ i in s.U.f, ∀ j,
      let t := (b i).term j
      deg (word t) = t.g ∧ (word t).width = y i
  allowed : Allowed s.U s.K s.F b.use
  spare : RoleSpare s.U b.use

/-- Swarm eligibility. -/
structure Swarm (x : Qty) (b : Batch M.N) : Prop extends Shoal s x b where
  white : s.F.White x
  markers : ∃ (t : ℝ), ∀ᶠ i in s.U.f,
    ∃ m : (b i).idx → Marker,
      (∀ j, (s.K i).Marked (word ((b i).term j)) (m j) ∧
        (m j).slots = s.F.slots ∧ s.Gate (m j)) ∧
      ∑ j, (M.bench i).rank ((b i).term j).aux * (s.s i).unit (m j) ≤ t

/-- Lighter, regular, not yet marked. -/
structure Draftable (x : Qty) (b : Batch M.N) : Prop extends Shoal s x b where
  white : s.F.White x
  regular : ∀ᶠ i in s.U.f, (b.use i).Regular
  bound : ∃ c, ∀ᶠ i in s.U.f, weight M b i ≤ c

section value

variable (p : Lamps M)

/-- Negligible cost at unit scale. -/
def Thin (X : ∀ i, (p i).C) : Prop :=
  Tendsto (fun i => (p i).ν (X i)) s.U.f (𝓝 0)

/-- Inclusion in unit gauging. -/
def Subtle {X : ∀ i, (p i).C} (U V : ∀ i, Sb (X i)) :=
  Thin s p fun i => (U i).defect (V i)

variable (M) in
/-- Unmasked matrix. -/
def Tape (a b : Batch M.N) :=
  ∀ i, Mat (M.R i) (M.bench i).A (a i) (b i)

namespace Tape
variable {a b : Batch M.N} (f : Tape M a b)

abbrev val (i) : Mat (M.R i) (M.bench i).A (a i) (b i) := f i

def wr (c : Batch M.N) : Tape M (a.mul c) (b.mul c) :=
  fun i => (f.val i).wr (c i)

def Uses (U : UFrame I) (r : Region M) : Prop :=
  ∀ᶠ i in U.f, ∀ k l, (M.bench i).s.Supports (r i) ((f.val i).at k l).arr

def map (i : I) : Mor (glow p a i) (glow p b i) :=
  (p i).eye.map (M.fire i (f.val i))

def Neutral :=
  Thin s p (fun i => (f.map p i).ker.obj) ∧
  Thin s p (fun i => (f.map p i).range.quot)

variable {p}
def Sends (P Q : Plate p) :=
  ∀ (u : Receipts M a) (v : Receipts M b), Receipts.Valid s.U u → Receipts.Valid s.U v →
    Subtle s p (fun i => (f.map p i).push (P.claim u i)) (Q.claim v)

def Fills (P Q : Plate p) :=
  ∀ (u : Receipts M a) (v : Receipts M b), Receipts.Valid s.U u → Receipts.Valid s.U v →
    Subtle s p (Q.claim v) (fun i => (f.map p i).push (P.claim u i))

end Tape

def MX.tape {a b} (f : MX M a b) (k : ∀ i, M.Mask i) : Tape M a b :=
  fun i => f.val i (k i)

variable {p}

/-- Tight coupon preservation. No marker comparisons, no year-width ordering. -/
def Tight (x y : Qty) (P Q : Plate p) :=
  ∀ ⦃a b⦄, Swarm s x a → Swarm s y b → ∀ f : Tape M a b, f.Sends s P Q

end value

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
