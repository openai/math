module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Token

/-!
# A clock family on a fixed shape

Papers 4,5. Part of arithmetic station data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Filter

/-- Family of palettes with a fixed face of names; names outside ignored. -/
@[ext]
structure Ramp {Leg : Type} (c : ClockData Leg) (I : Type) where
  shape : Face
  colors : I → Col → c.Color

namespace Ramp

variable {Leg I J : Type} {c : ClockData Leg}

def col (x : Ramp c I) (a : Col) : I → c.Color := fun i ↦ x.colors i a

@[simp]
theorem col_apply (x : Ramp c I) (a : Col) (i : I) : x.col a i = x.colors i a := rfl

def reindex (x : Ramp c I) (f : J → I) : Ramp c J := ⟨x.shape, x.colors ∘ f⟩

@[simp]
theorem reindex_shape (x : Ramp c I) (f : J → I) : (x.reindex f).shape = x.shape := rfl

@[simp]
theorem reindex_colors (x : Ramp c I) (f : J → I) (j : J) :
    (x.reindex f).colors j = x.colors (f j) := rfl

def shift (x : Ramp c I) (r : I → Leg → ℝ) : Ramp c I :=
  ⟨x.shape, fun i a ↦ c.shift (r i) (x.colors i a)⟩

@[simp]
theorem shift_shape (x : Ramp c I) (r : I → Leg → ℝ) : (x.shift r).shape = x.shape := rfl

@[simp]
theorem shift_colors (x : Ramp c I) (r : I → Leg → ℝ) (i : I) (a : Col) :
    (x.shift r).colors i a = c.shift (r i) (x.colors i a) := rfl

/-- Ramp extension. -/
structure LE (l : Filter I) (x y : Ramp c I) : Prop where
  sub : x.shape ⊆ y.shape
  eq : ∀ᶠ i in l, ∀ a ∈ x.shape, x.colors i a = y.colors i a

variable {l : Filter I} {m : Filter J} {x y z : Ramp c I}

@[simp]
theorem LE.refl : LE l x x := ⟨le_rfl, Eventually.of_forall fun _ _ _ ↦ rfl⟩

theorem LE.trans (h : LE l x y) (k : LE l y z) : LE l x z :=
  ⟨h.sub.trans k.sub, (h.eq.and k.eq).mono fun _ H _ ha ↦
    (H.1 _ ha).trans (H.2 _ (h.sub ha))⟩

theorem LE.col {a : Col} (h : LE l x y) (ha : a ∈ x.shape) :
    x.col a =ᶠ[l] y.col a :=
  h.eq.mono fun _ hi ↦ hi a ha

theorem LE.reindex {f : J → I} (h : LE l x y) (hf : Tendsto f m l) :
    LE m (x.reindex f) (y.reindex f) :=
  ⟨h.sub, hf.eventually h.eq⟩

theorem LE.shift (h : LE l x y) (r : I → Leg → ℝ) :
    LE l (x.shift r) (y.shift r) :=
  ⟨h.sub, h.eq.mono fun i hi _ ha ↦ congrArg (c.shift (r i)) (hi _ ha)⟩

def All (x : Ramp c I) (P : (I → c.Color) → Prop) : Prop :=
  ∀ a ∈ x.shape, P (x.col a)

theorem All.mono {P : (I → c.Color) → Prop} (hy : y.All P) (h : LE l x y)
    (hp : ∀ ⦃x y⦄, P x → x =ᶠ[l] y → P y) : x.All P :=
  fun a ha ↦ hp (hy a (h.sub ha)) (h.col ha).symm

end Ramp

end OAI.NumberTheory.Langlands.LatticeModifications
