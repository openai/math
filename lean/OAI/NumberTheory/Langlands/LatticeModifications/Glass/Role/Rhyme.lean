module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Actor
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Pier

/-!
# Scores within a word
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

variable {X : Role U r} (b : Audio f C P v)

namespace Role

def Rhymes (X : Role U r) (b : Audio f C P v) (s t : Tint) :=
  ∀ i x, (X.play b s).cut i x = (X.play b t).cut i x

lemma Rhymes.refl (X : Role U r) (s) : X.Rhymes b s s := fun _ _ => rfl

lemma Rhymes.bead {s t} (h : X.Rhymes b s t) (e : Plays X.A k)
    (g) {i} (m : Pass N i) (x d) :
    X.bead b e s g m x d = X.bead b e t g m x d :=
  congrArg (genTail (v.W i) (v.width i * g)) (h i _)

variable [Serre.Available.{u}] [U.CI] (pier : Pier.{u} f l)

include pier

lemma hues (a : X.active) :
    Drum.Tinting U X.d r b.vox (f.gears S.chassis) P X.A X.t :=
  pier.tint r b.vox b.has _ _ _ _ _ X.valid a

lemma rhyme (a : X.active) {s t : Tint} (h : ∀ j ∈ X.A, s j = t j) : X.Rhymes b s t :=
  fun i x => le_antisymm ((hues b pier a).mono _ _ (fun j hj => (h j hj).ge) i x)
    ((hues b pier a).mono _ _ (fun j hj => (h j hj).le) i x)

end Role

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
