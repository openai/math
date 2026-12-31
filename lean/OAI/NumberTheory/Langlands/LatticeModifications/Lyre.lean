module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.NumberTheory.Langlands.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.CategoryTheory.Langlands.Reduction

/-!
# Uniform raw contact at pose level, from individual voltage contact
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Filter
set_option autoImplicit false

universe u

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {U : UFrame I} {A : Badges} {r : Station I l y}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

def Vox.Chord (D : Vox R p C)
    {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
    (x : Chip) {m : Micro} {j : m.Leaf}
    (X Y : h.Songs p m j) (T : ℝ) : Prop :=
  (D.vibe X).Taut x ∧ (D.vibe Y).Taut x ∧
    dist (((D.vibe X).voltage x).point T) (((D.vibe Y).voltage x).point T)
      ≤ T / (4*m.peak^6)

/-- Agreement through a long enough duration at every leaf. -/
def Station.Unison (r : Station I l y) (A : Badges) (i : I) (D : Vox R p C)
    (X Y : r.poses A i) (H : ℝ) : Prop :=
  ∀ b : A, ∀ j, ∃ T : ℝ,
    (r.micro i b).lg^2 * H ≤ T ∧

    D.Chord (r.x b) (r.joints A i X b j) (r.joints A i Y b j) T

def Fleet.Lyre (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {I : Type u} {U : UFrame I} {y : ℕ → S.QuakeShape}
    {r : Station I l y} {A : Badges}, r.Valid U A →
  ∀ {ε}, 0 < ε →
  ∀ᶠ i in U.f,
    ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C]
      {D : Vox R p C}, f.has D →
    ∀ {X Y : r.poses A i} {H}, 0 < H → r.Unison A i D X Y H →
    ∀ P, gap (genRed H (r.cut D P A i X)) (genRed H (r.cut D P A i Y)) ≤
      r.quota P A i * (ε * H)

end OAI.NumberTheory.Langlands.LatticeModifications

