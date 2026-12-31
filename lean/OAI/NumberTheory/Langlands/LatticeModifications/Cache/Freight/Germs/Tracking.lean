module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Germs.GermOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Carry

/-! Reasoning yearwise for Germs -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open _root_.CategoryTheory

namespace Germs
variable {C : Type*} [Category* C] {T : Type} {l : Filter T}
variable {x y z x' y' : Germs l C}

/-- Representatives -/
def Track (f : x ⟶ y) (g : Family x y) := of g = f

theorem track (f : Family x y) : Track (of f) f := rfl

theorem track_rep (f : x ⟶ y) : Track f (rep f) := of_rep _

variable {f : x ⟶ y} {g : Family x y} {f' : x' ⟶ y'} {g' : Family x' y'}
variable {i : x ≅ x'} {u : Family x x'} {j : y ≅ y'} {v : Family y y'}

namespace Track

theorem id (x : Germs l C) : Track (𝟙 x) (fun _ => 𝟙 _) := rfl

theorem eq (h : Track f g) {f' : x ⟶ y} {g' : Family x y} (k : Track f' g') :
    f = f' ↔ ∀ᶠ t in l, g t = g' t := by
  rw [← Germs.eq, h, k]

theorem eventually (h : Track f g) : ∀ᶠ t in l, rep f t = g t :=
  ((track_rep f).eq h).mp rfl

theorem congr (h : Track f g) {g' : Family x y} (e : ∀ᶠ t in l, g t = g' t) :
    Track f g' := ((Germs.eq ..).mpr e).symm.trans h

theorem comp {a : y ⟶ z} {b} (h : Track f g) (k : Track a b) :
    Track (f ≫ a) (fun t => g t ≫ b t) := by rw [← h, ← k]; rfl

theorem inv {w} (h : Track i.hom u) (k : ∀ᶠ t in l, u t ≫ w t = 𝟙 _) :
    Track i.inv w := by
  unfold Track
  rw [← cancel_epi i.hom, Iso.hom_inv_id]
  exact ((h.comp (track w)).eq (id _)).mpr k

theorem carry (hi : Track i.hom u) (hj : Track j.hom v)
    (hf : Track f g) (hf' : Track f' g') :
    Carry i j f f' ↔ ∀ᶠ t in l, g t ≫ v t = u t ≫ g' t :=
  (hf.comp hj).eq (hi.comp hf')

variable [Limits.HasZeroMorphisms C]

theorem isIso (h : Track f g) : IsIso f ↔ ∀ᶠ t in l, IsIso (g t) := by
  rw [← h, Germs.isIso]

theorem draw {u} {p : x' ⟶ x'} {q}
    (hi : Track i.inv u) (hj : Track j.hom v)
    (hf : Track f g) (hp : Track p q) (hf' : Track f' g') :
    Draw i j f p f' ↔ ∀ᶠ t in l, IsIso (q t) ∧ q t ≫ u t ≫ g t ≫ v t = g' t := by
  rw [Draw, hp.isIso, (hp.comp (hi.comp (hf.comp hj))).eq hf', eventually_and]

