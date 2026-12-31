module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Batten
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.Radial
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.Box

/-!
# Common exposure library for mosaic mint poses

An integral arithmetic representative off bad primes gives simultaneously
readable exposures for *all* integral bases (in suitable baseline bases
depending on the sector). The bases need not be consistent between polygons
or between factors. For finitely many donors one can choose a representative
integral at all of them by weak approximation.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open MGL FieldSetup

namespace FieldSetup.QuakeShape

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  (a : S.QuakeShape) (s : Bool) (m : Mosaic (a.arr s).word)

/-- Stronger finite reduction assertion through depth log p. -/
structure Radii where
  base : MGL S.n (Adele F) → (p : Nat.Primes) → S.Scope p → m.Bases (AinfC p)
  short (p : Nat.Primes) (l : S.Scope p) :
    ∃ Y : Set ((a.star l).String s), Y.Finite ∧
      ∀ h (v : m.Levels) (δ : m.Bases ℤ),
        ∃ y ∈ Y, Tags.String.Box
          (Tags.depth p (Tilt p (Cp p))) (fun _ => Digit.logP p)
          (a.mint s l m v (base h p l * m.sendBases (Int.castRingHom _) δ)) y
  reads (h) (v : m.Levels) (δ : m.Bases ℤ)
      (t : S.clock.Color) (w : S.clock.Variant) (j : ℝ) (k : Offset S.n F) :
    ∃ b : S.Batten, b.Step ∧
      ∀ (p : Nat.Primes) (l : S.Scope p),
        primePart p h ∈ AtPrime.maxK S.n F p →
        S.clock.Strict (a.order s) t →
        (∀ i, t i ∈ Set.Icc shutter (shutter + Digit.logP p)) →
        let x : (a.star l).Site s :=
          ⟨a.mint s l m v (base h p l * m.sendBases (Int.castRingHom _) δ), toAuto h⟩
        b.Reads l ((x.offset k).path (S.dial t w) none j)

end FieldSetup.QuakeShape

class HaveRadial : Prop where
  radii {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    (a : S.QuakeShape) (s : Bool) (m : Mosaic (a.arr s).word) :
    Nonempty (a.Radii s m)

lemma HaveRadial.readings [HaveRadial] {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    (a : S.QuakeShape) (s : Bool) (m : Mosaic (a.arr s).word)
    (h : MGL S.n (Adele F)) :
    ∃ g : (p : Nat.Primes) → S.Scope p → m.Bases (AinfC p),
      ∀ (v : m.Levels) (δ : m.Bases ℤ) (t : S.clock.Color) (w : S.clock.Variant)
        (j : ℝ) (k : Offset S.n F),
      ∃ b : S.Batten, b.Step ∧
        ∀ (p : Nat.Primes) (l : S.Scope p),
          primePart p h ∈ AtPrime.maxK S.n F p →
          S.clock.Strict (a.order s) t →
          (∀ i, t i ∈ Set.Icc shutter (shutter + Digit.logP p)) →
          let x : (a.star l).Site s :=
            ⟨a.mint s l m v (g p l * m.sendBases (Int.castRingHom _) δ), toAuto h⟩
          b.Reads l ((x.offset k).path (S.dial t w) none j) := by
  obtain ⟨r⟩ := radii a s m
  exact ⟨_, r.reads h⟩

end OAI.NumberTheory.Langlands.LatticeModifications

