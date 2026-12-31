module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
public import OAI.NumberTheory.Langlands.LatticeModifications.Cue.Cue

/-!
# Serving finite Cues

Meaning: for a finite list of plays and a chosen height, one can jointly sell
the desired packing services in an Era: in addition to a box-window Fair
one gets exposure of the high and detection relative to the dust floor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Crystal

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I} {J : Type}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{0}]
  {r : Station I l y} {v : Viewport U}

def Aerial.constantAlbum (V : UFrame J) {X : Aerial C} (x : X.Pic v) : X.Album V v where
  page _ := x
  bound := ⟨_, Eventually.of_forall fun _ => le_refl _⟩

namespace BoxOffice

open CategoryTheory.Langlands

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {M : Type*} (O : BoxOffice C r v)

abbrev Still (M : Type*) :=
  ∀ A, (M → ℝ) → (O.aerial A).Pic v

def Sings {Z} (E : Era r.v Z J) (V : UFrame J) (active : M → ℝ)
    (pic : O.Still M) (H : ℝ) (site : ∀ j, E.depot.racks j → M)
    (A : Badges) (f : M → ℝ) (a : ℝ) : Prop :=
  let hi := Aerial.constantAlbum V (pic A (f + H • active))
  let dust := Aerial.constantAlbum V (pic A f)
  ∀ (hv : O.valid A) (t : E.depot.Table), (∀ j i, t.fee j i = f (site j i)) →
    Exposure (O.rectangles E 1 A hv) t hi H ∧ Detects (O.rectangles E 1 A hv) t hi dust H a

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

structure Gig (Z : Finset ℕ) (T : Set Tolerance) (ok : Badges → Prop)
    (active : M → ℝ) (pic : O.Still M) (q : Cue M) (times : ℝ → Prop) : Prop where
  sound : q.Sound ok
  active_range x : active x ∈ Set.Icc 0 1
  valid {A} : ok A → O.valid A
  book (H : ℝ) (hp : 0 < H) (ht : times H)
    (K : Type) [Finite K] (A : K → Badges) (f : K → M → ℝ) (a : K → ℝ)
    (plays : ∀ k, q.plays (A k) (f k) (a k)) :
    ∃ (J : Type) (V : UFrame J) (E : Era r.v Z J) (w : ℝ) (site : ∀ j, E.depot.racks j → M),
      0 ≤ w ∧ w ≤ q.budget ∧ Nonempty (O.Fair E V w 1 T ok) ∧
      (∀ j i, active (site j i) = 1) ∧
      ∀ k, O.Sings E V active pic H site (A k) (f k) (a k)

end BoxOffice
end OAI.NumberTheory.Langlands.LatticeModifications
