module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Bouquet
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Detect

/-!
# No repetition of a marked reduction

Use the fastest reading (even at crossings). As in `rates:negative`
we compare **after** real alignment, so a "real point" here need
not have a fixed global lift. In `SamePoint`, a Window can change
the p-marking by J and the away marking by the away level subgroup;
it cannot change the archimedean position.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open Filter FieldSetup Scope

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {r : Station I l y}
    {A : Badges} {b : Bouquet r}

variable {q : l.Quake} {s : Bool}

/-- The marked site at offset `g` from this root. -/
def address (x : q.Loupe (fun _ => s)) (g : Offset S.n F) : q.Site s :=
  ⟨x.center.string s, x.addr g⟩

def SamePoint (x y : q.Site s) : Prop :=
  ∃ w : l.Window, w.1 = 1 ∧ (x.window w).Common y ∧
    Quake.SameReduction (x.window w).string y.string

def Bunch.Separated {k : ℕ} (b : Bunch r k) (U : UFrame I) : Prop :=
  ∀ᶠ i in U.f, ∀ a a', ∀ x ∈ b.root i a, ∀ y ∈ b.root i a',
    ∀ g ∈ interior (b.mask a : Set _), ∀ h ∈ interior (b.mask a' : Set _),
    SamePoint (address x g) (address y h) → a = a' ∧ g = h

def Bouquet.Separated (b : Bouquet r) (U : UFrame I) (A : Badges) : Prop :=
  ∀ k ∈ A.slots, (b.slot k).Separated U

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
