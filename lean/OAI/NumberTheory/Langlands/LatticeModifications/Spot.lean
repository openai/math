module

public import OAI.NumberTheory.Langlands.LatticeModifications.Linked
public import OAI.NumberTheory.Langlands.LatticeModifications.Blot.Front

/-!
# Point spots over venue sequences

Defining the allowed poses for a box. No tier restriction; such an
implication should be separately checked (given a lower bound for the
specified contact depth).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

def Blot.spot (b : Blot S) {q : l.Quake} (y : q.String false) (t : ℝ) :
    Set q.Pair :=
  {x | q.Contact b.w t y (x.string false) ∧ x.label ∈ b.trace}

lemma Blot.spot_down {b : Blot S} {q : l.Quake} (y : q.String false) {u t}
    (n : S.clock.Native p (q.shape.order false) b.w) (h : u ≤ t) :
    b.spot y t ⊆ b.spot y u :=
  fun _ hx => ⟨hx.1.down h n, hx.2⟩

variable {I J : Type*} {y : ℕ → S.QuakeShape}

/-- Fixed blot and varying center string (may be missing on bad years). -/
@[ext] structure Fleck (v : I → Venue l y) (j : ℕ) where
  blot : Blot S
  center : ∀ i, Option (((v i).quake j).String false)

namespace Fleck

variable {v : I → Venue l y} {j : ℕ}
  (f : Fleck v j) {Z : Finset ℕ}

def zone (i : I) (t : ℝ) : Set ((v i).quake j).Pair :=
  {x | ∃ y ∈ f.center i, x ∈ f.blot.spot y t}

def Zone (i : I) (t : ℝ) (P : (v i).Pose Z) : Prop :=
  ∃ h, P.pair ⟨j,h⟩ ∈ f.zone i t

lemma zone_of {i} {z} (h : f.center i = some z) (t : ℝ) :
    f.zone i t = f.blot.spot z t := by ext; simp [zone, h]

lemma zone_down {i} {u t}
    (n : S.clock.Native p ((y j).order false) f.blot.w) (h : u ≤ t) :
    f.zone i t ⊆ f.zone i u :=
  fun _ ⟨z, a, hz⟩ => ⟨z, a, Blot.spot_down z n h hz⟩

lemma Zone.down {f : Fleck v j} {i} {P : (v i).Pose Z} {u t} (h : f.Zone i t P)
    (n : S.clock.Native p ((y j).order false) f.blot.w) (h' : u ≤ t) :
    f.Zone i u P :=
  let ⟨_, hz⟩ := h; ⟨_, f.zone_down n h' hz⟩

lemma restrict_iff {i t} {P : (v i).Pose Z} {Z'} (h : Z' ⊆ Z) (hj : j ∈ Z') :
    f.Zone i t (P.restrict h) ↔ f.Zone i t P :=
  ⟨fun ⟨_, hz⟩ => ⟨h hj, hz⟩, fun ⟨_, hz⟩ => ⟨hj, hz⟩⟩

def reindex (g : J → I) : Fleck (v ∘ g) j :=
  ⟨f.blot, fun i => f.center (g i)⟩

end Fleck

end OAI.NumberTheory.Langlands.LatticeModifications
