module

public import OAI.NumberTheory.Langlands.LocalWD.Comparison
public import OAI.NumberTheory.Langlands.LocalWDDefs
public import OAI.NumberTheory.Langlands.WD.Morphism
public import OAI.NumberTheory.Langlands.WDOps

/-!
# WD realization functor

From a comparison ring, on admissible objects, construct realization.
Also assembly (of the two local cases, eventually).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD

/-- Realization functor data. -/
structure Realization (k G W : Type) [Field k] [CharZero k] [Group G] [Group W]
    [TopologicalSpace W] [WeilDegree W] where
  obj (X : FRep k G) : WD k W
  map {X Y : FRep k G} (f : X.Hom Y) : (obj X).Hom (obj Y)

namespace Comparison

variable {k G W S : Type} [Field k] [CharZero k] [Group G] [Group W]
  [TopologicalSpace W] [WeilDegree W] [CommRing S] [Algebra k S]
  (C : Comparison k G W S) {X Y : FRep k G}

/-- Admissible: admits a comparison frame. -/
def Admissible (X : FRep k G) : Prop := ∃ D, Nonempty (C.Frame X D)

open Classical in
def obj (X : FRep k G) : WD k W :=
  if h : C.Admissible X then h.choose else 0

def frame (h : C.Admissible X) : C.Frame X (C.obj X) := by
  rw [obj, dite_eq_left h]
  exact Classical.choice h.choose_spec

open Classical in
/-- WD realization from comparison. Zero for non-admissible. -/
def realization : Realization k G W where
  obj := C.obj
  map {X Y} f :=
    if h : C.Admissible X ∧ C.Admissible Y then (C.frame h.1).map (C.frame h.2) f
    else 0

/-- Characterization via a family of frames. -/
structure Compatible (R : Realization k G W) (good : FRep k G → Prop) where
  frame {X : _} : good X → C.Frame X (R.obj X)
  map_eq {X Y : _} (hX : good X) (hY : good Y) (f : X.Hom Y) :
    R.map f = (frame hX).map (frame hY) f

def compatible {R : Realization k G W} (h : R = C.realization) {good : FRep k G → Prop}
    (hadm : ∀ X, good X → C.Admissible X) : C.Compatible R good := by
  subst h
  exact ⟨fun h => C.frame (hadm _ h),
    fun hX hY _ => dite_eq_left (And.intro (hadm _ hX) (hadm _ hY))⟩

end Comparison

namespace Local

abbrev At (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] :=
  Realization (QpBar p) (AbsGal K) (LocalWeil K)

@[instance_reducible] def assemble
    (r : ∀ (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      (p : ℕ) [Fact p.Prime], At K p) : LocalWDData where
  localWD := (r _ _).obj
  localWDMap _ _ f := (r _ _).map f

def extract [LocalWDData] (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] : At K p where
  obj := FRep.localWD
  map := FRep.localWDMap _

end Local
end OAI.NumberTheory.Langlands.LocalWD
