module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quake
public import OAI.NumberTheory.Langlands.LatticeModifications.ToriString
public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.Reflex
public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.Fit
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Cursor

/-!
# A ledger for direct toric pulses

Conventions:

* `η` rank-one cocharacters, positive for down steps. Must sum to 0.
* `x` packet offsets: idèles **inverse** the motion-class reps.
  Thus `-(Idele.time _ x).toAdd` is actual motion time.
* `k` fold turns. **Not** the disk lags. Those are extra, packetwise,
  after applying the motion offsets.
* `a` folded shape; `a.step` already has turns applied.
* Arch frame offsets for a row: incorporate by multiplying `h` on the
  right (gives new ledger).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Tori

variable {F : Type} [Field F] [NumberField F]

/-- Ledger shared across rows for fixed arch offset. -/
structure Ledger (S : FieldSetup F) (J : Type) where
  step : S.Leg → Step S.n S.Emb
  η : S.Leg → Cochar S.n S.Emb
  packet : S.Leg → Option J
  h : MGL S.n (Adele F)

variable {S : FieldSetup F} {p : Nat.Primes}

/-- A way of reading at a scope. -/
structure Scope.Stop (l : S.Scope p) (J : Type) where
  x : J → Idele S.E
  k : S.Leg → ℤ
  a : S.QuakeShape
  s : Bool

namespace Ledger

variable {J : Type} (L : S.Ledger J)

structure OK (B : Finset Nat.Primes) : Prop where
  steps (i) : (L.step i).Matches (L.η i)
  zero : ∑ i, L.η i = 0
  used (j : J) : ∃ i, L.packet i = some j
  apt (v : FinPlace F) : v.p ∉ B → MGL.eval v.toPlace L.h ∈ MGL.diag.range

/-- Ready on static (= nonpacket) legs of the unfolded dial. -/
structure Static (d : S.Dial) : Prop where
  t₁ (i) : L.packet i = none → shutter ≤ d.t₁ i
  t₂ (i) : L.packet i = none → shutter ≤ d.t₂ i
  t₃ (i) : L.packet i = none → shutter ≤ d.t₃ i
  extra (i) : L.packet i = none → 0 < d.power (.inl i) → shutter ≤ d.extra (.inl i)

/-- Packet entries assigned to legs, default `z`. -/
def assign {A : Type} (z : A) (f : J → A) (i : S.Leg) : A :=
  ((L.packet i).map f).getD z

def shifted (x : J → Idele S.E) : MGL S.n (Adele F) :=
  motion L.η (L.assign 1 x) L.h

/-- Time shift of the assigned motion. -/
def time (x : J → Idele S.E) (i : S.Leg) : ℝ :=
  -(Idele.time _ (L.assign 1 x i)).toAdd

variable {l : S.Scope p} (T : l.Stop J)

def reads : Prop :=
  ∀ i, T.a.step i = (L.step i).map (l.perm ^ T.k i)

def c := fold L.η l.perm T.k

def D := disp L.η l.perm T.k

/-- `d` unfolded, `d'` folded. -/
structure At (d d' : S.Dial) : Prop where
  reads : L.reads T
  ready : Cursor.Ready (T.a.arr T.s) p d'
  t₁ (i) : d.t₁ i + L.time T.x i = d'.t₁ i + T.k i * Digit.logP p
  t₂ (i) : d.t₂ i + L.time T.x i = d'.t₂ i + T.k i * Digit.logP p
  t₃ (i) : d.t₃ i + L.time T.x i = d'.t₃ i + T.k i * Digit.logP p
  power (i) : d.power (.inl i) = d'.power (.inl i)
  extra (i) : 0 < d.power (.inl i) →
    d.extra (.inl i) + L.time T.x i = d'.extra (.inl i) + T.k i * Digit.logP p

end Ledger
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
