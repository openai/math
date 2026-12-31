module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Voice
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.Adjoin

/-!
# Literal marker bath in a thermal system

See P8. Markers hold finite-precision values, with uniform
residue digits of decreasing temperature (most arithmetically
significant first). Here are definitions only. In this construction we
use the literal entropy product at each finite precision (the thermal
system) and need neither noisy-channel simulation nor a rigidity
theorem for arbitrary physical rays.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {A B : Alphabet} {S : Static} (T : Thermal S) {n : ℕ}

/-- Repeated alphabet. -/
abbrev Coil (A : Alphabet) (n : ℕ) : Alphabet := Lab.ofFinite (Fin n → A)

namespace Coil

def cons (A : Alphabet) (n : ℕ) : (A.prod (Coil A n)).Gate (Coil A (n+1)) :=
  ⟨Fin.consEquiv (fun _ => A), trivial⟩

/-- Pack independent flags. -/
def pack : {n : ℕ} → (Fin n → S.Flag A) → S.Flag (Coil A n)
  | 0, _ => 0
  | _+1, f => S.run (cons _ _).port (S.screen.adjoin (f 0) (pack (f ∘ Fin.succ)))

end Coil

/-- An encoding of a label in uniform digits. -/
structure Reel (A : Alphabet) (n : ℕ) where
  Chip : Alphabet
  enc : A.Gate (Coil Chip n)

namespace Reel

variable (e : Reel A n)

def pack (f : Fin n → S.Flag e.Chip) : S.Flag A :=
  S.run e.enc.symm.port (Coil.pack f)

/-- Same prefix at stage i (digits < i). -/
def Agree (i : Fin n) (x y : A) : Prop :=
  ∀ j, j < i → e.enc x j = e.enc y j

/-- Temperature of digit i. Number of stages after i. -/
def temp (i : Fin n) : ℝ := n - 1 - (i.val : ℝ)

end Reel

namespace Thermal

/-- Cooling profile for a reel. Also given by one heating tick per prefix. -/
def lag (e : Reel A n) : S.Flag A :=
  e.pack (fun i => T.heat _ (Reel.temp i))

/-- One heating tick; reads the partition with equivalence relation r. -/
def Reads (F : S.Flag A) (r : A → A → Prop) : Prop :=
  ∃ (B : Alphabet) (p : Port B A),
    F = T.tag p 1 ∧ ∀ x y, p.get x = p.get y ↔ r x y

/-- Right-associated sum of heating ticks, reading the specified
partitions in order. -/
def Walk : {n : ℕ} → S.Flag A → (Fin n → A → A → Prop) → Prop
  | 0, F, _ => F = 0
  | _+1, F, r => ∃ X Y, F = X + Y ∧ T.Reads X (r 0) ∧ Walk Y (r ∘ Fin.succ)

end Thermal

variable {R : Type} [CommRing R] [Finite R]

namespace DigitPack

variable (g : DigitPack R)

abbrev strip : Reel g.Solo g.D :=
  ⟨Lab.ofFinite R, ⟨g.enc, trivial⟩⟩

abbrev strips (ι : Type) [Finite ι] : Reel (g.Mark ι) g.D :=
  ⟨Lab.ofFinite (ι → R),
   ⟨(Equiv.piCongrRight (fun _ => g.enc)).trans (Equiv.piComm (fun _ _ => R)), trivial⟩⟩

end DigitPack

namespace Thermal

def bathSolo (g : DigitPack R) : S.Flag g.Solo :=
  T.lag g.strip

def bath (g : DigitPack R) (ι : Type) [Finite ι] : S.Flag (g.Mark ι) :=
  T.lag (g.strips ι)

end Thermal

variable {ι : Type} [Finite ι]

def Bank.bath (b : Bank R ι) : b.S.Flag b.Mkr := b.T.bath b.g ι

def Rig.bath {I : Type} {U : UFrame I} (b : Rig U R ι) : b.Marker := fun i => (b i).bath

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
