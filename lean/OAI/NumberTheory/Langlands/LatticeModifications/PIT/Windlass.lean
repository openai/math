module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite

/-!
# Horizontal switches

Switch two marked batches of common limiting width (possibly signed),
with any compatible payload carried along (such that the total
width is white). The steps are supported unmasked tape maps.
Require each to preserve ambient glow up to thin discrepancies,
and similarly any plate self-squeezing at the total width.

Importantly the switch itself need not look at the payload; only its
reserved inventory.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Topology

variable {I : Type} {M : Machine I} (s : Station I)

structure Sack (M : Machine I) where
  box : Batch M.N
  year : I → Qty
  mark : ∀ i, (box i).idx → Marker

namespace Sack

variable (b : Sack M)

def mass (i : I) : ℝ :=
  ∑ j, (M.bench i).rank ((b.box i).term j).aux * (s.s i).unit (b.mark i j)

/-- Eligibility: low markers allowed. -/
structure Valid (x : Qty) (c : ℝ) : Prop where
  approaches : Approaches s.U s.F b.year x
  allowed : Allowed s.U s.K s.F b.box.use
  spare : RoleSpare s.U b.box.use
  term : ∀ᶠ i in s.U.f, ∀ j,
    let t := (b.box i).term j
    deg (word t) = t.g ∧ (word t).width = b.year i ∧
    (s.K i).Marked (word t) (b.mark i j) ∧
    (b.mark i j).slots = s.F.slots ∧ s.Gate (b.mark i j)
  converges : Tendsto (b.mass s) s.U.f (𝓝 c)

def Fit (Y : I → Tokens) :=
  ∀ᶠ i in s.U.f, Disjoint (b.box.use i) (Y i) ∧ ∀ j, (s.K i).Before (Y i) (b.mark i j).word

def Mono (m : I → Marker) :=
  ∀ᶠ i in s.U.f, ∀ j, b.mark i j = m i

def Serene :=
  ∀ᶠ i in s.U.f, (b.box.use i).Regular

/-- Payload; earlier than the markers by inventory fitness. -/
structure Load (Y : I → Tokens) (y : Qty) (d : Batch M.N) : Prop where
  width : ∃ w, Approaches s.U s.F w y ∧
    ∀ᶠ i in s.U.f, ∀ j,
      let t := (d i).term j
      deg (word t) = t.g ∧ (word t).width = w i
  reserve : ∀ᶠ i in s.U.f, d.use i ⊆ Y i
  bound : ∃ c, ∀ᶠ i in s.U.f, weight M d i ≤ c

/-- Windlass step between two such sacks. -/
structure Lulls (x : Qty) (Y : I → Tokens) (r : Region M)
    (a b : Sack M) (f : Tape M a.box b.box) : Prop where
  uses : f.Uses s.U r
  fees : ∀ᶠ i in s.U.f, a.year i ≤ b.year i
  keeps {p : Lamps M} : Aboard s p →
    ∀ {y d}, Load s Y y d → s.F.White (x+y) →
      (f.wr d).Neutral s p ∧
      ∀ P : Plate p, Squeeze s (x+y) (x+y) P P → (f.wr d).Fills s P P

/-- Zigzag; `P` can impose additional conditions at every node. -/
inductive Windlass (x : Qty) (c : ℝ) (Y : I → Tokens) (r : Region M)
    (P : Sack M → Prop) : Sack M → Sack M → Prop where
| step {a b : Sack M} (f : Tape M a.box b.box) :
    a.Valid s x c → a.Fit s Y → P a →
    b.Valid s x c → b.Fit s Y → P b →
    Lulls s x Y r a b f →
    Windlass x c Y r P a b
| symm {a b} :
    Windlass x c Y r P a b → Windlass x c Y r P b a
| trans {a b d} :
    Windlass x c Y r P a b → Windlass x c Y r P b d → Windlass x c Y r P a d

/-- Mono-markers, assumptions explicit even if sack empty. -/
structure FitsMono (Y : I → Tokens) (m : I → Marker) : Prop where
  fit : b.Fit s Y
  mono : b.Mono s m
  ok : ∀ᶠ i in s.U.f, (m i).slots = s.F.slots ∧
    s.Gate (m i) ∧ (s.K i).Before (Y i) (m i).word
  allowed : Allowed s.U s.K s.F (fun i => (m i).word)
  spare : RoleSpare s.U (fun i => (m i).word)

def High (m : I → Marker) :=
  ∀ᶠ i in s.U.f, (m i).low = false

end Sack

open Sack

/-- Horizontal delivery specification. -/
def HorizontalLaw (s : Station I) (M : Machine I) :=
  ∀ Y, Allowed s.U s.K s.F Y → s.Open Y →
    ∀ r, BankZone s.U r →
    ∀ {x c} (a b : Sack M), a.Valid s x c → b.Valid s x c →
    ∀ m n, a.FitsMono s Y m → b.FitsMono s Y n →
      -- Same marker: zigzag can keep it
      (m = n →
        Windlass s x c Y r
          (fun z => z.Mono s m ∧
            (High s m → a.Serene s → b.Serene s → z.Serene s)) a b) ∧
      -- Comparing a high marker with a second high or a later low
      (High s m →
        (High s n ∨
          (∀ᶠ i in s.U.f, (s.K i).key (m i).addr < (s.K i).key (n i).addr)) →
        Windlass s x c Y r (fun _ => True) a b)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
