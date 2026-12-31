module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult

/-!
# Gallery: aperture syntax for single/exposed and fused exposures

* `Slate`: a bounded batch (no grade requirement)
* `tray` battery, `full` passive ambient, `solo` reading of `full` as Age meal
* `fuse`: the analogous reading from a passive tensor in a pair of slates,
  defined as an arrow (not necessarily invertible).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}

variable (f m)

abbrev Starlight.press := (f.years I).machine m
abbrev Starlight.lamp := (f.years I).lamp m

structure Slate (f : Starlight) (U : UFrame I) (m : f.records I) where
  box : Batch (f.press m).N
  trim : ∃ c, ∀ᶠ i in U.f, f.B.rank ((f.press m).value box i) ≤ c

variable {f m}

namespace Slate
variable (s t : Slate f U m)

abbrev tray : Bench.thread U (fun _ => f.B) :=
  ⟨(f.press m).value s.box, s.trim⟩

theorem room : (plank U (f.lamp m)).ok (glow (f.lamp m) s.box) :=
  (f.setting U).ok s.tray

variable [Serre.Available.{0}]

abbrev full : f.A U := f.via U s.tray

def solo : IsoA (f.see U s.full) (meal U (f.lamp m) s.box) :=
  ((f.setting U).plan.totalIso _ s.room).symm

def fuse :
    Mor (f.see U (s.full ⊗ₒ t.full)) (meal U (f.lamp m) (s.box.mul t.box)) :=
  (f.see U).map ((f.via U).mul s.tray t.tray).hom ≫ₐ
  ((f.setting U).plan.totalIso _ ((f.setting U).ok (s.tray ⊗ₒ t.tray))).inv ≫ₐ
  (f.setting U).plan.totalMap _ _ (fun i =>
    ((f.lamp m) i).eval.map ((f.press m).mult i (s.box i) (t.box i)))

end Slate

variable [Serre.Available.{0}]

def Starlight.develop (f : Starlight) (U : UFrame I) {X : f.A U} (k : Sb (f.see U X)) : Sb X :=
  Classical.epsilon fun Q => (f.see U).sub Q = k

namespace Slate
variable (s t : Slate f U m)

def clip (k : Sb (meal U (f.lamp m) s.box)) : Sb s.full :=
  f.develop U (s.solo.hom.pull k)

def crop (k : Sb (meal U (f.lamp m) (s.box.mul t.box))) : Sb (s.full ⊗ₒ t.full) :=
  f.develop U ((s.fuse t).pull k)

end Slate

/-- Slot of film with an aperture; typically from an eye in a scope. -/
structure Photo (f : Starlight) (U : UFrame I) (m : f.records I) extends Slate f U m where
  w : Qty
  wire : f.A U
  ι : Mor wire toSlate.full
  mono : ι.Monic

namespace Photo
variable (s t : Photo f U m)

def once : Mor (f.see U s.wire) (meal U (f.lamp m) s.box) :=
  (f.see U).map s.ι ≫ₐ s.solo.hom

def twice :
    Mor (f.see U (s.wire ⊗ₒ t.wire)) (meal U (f.lamp m) (s.box.mul t.box)) :=
  (f.see U).map (s.ι ⊗ₐ t.ι) ≫ₐ s.fuse t.toSlate

def kernel {Z : Type} (r : Recipe U (f.lamp m) Z) (z : Z) : Sb (s.wire ⊗ₒ t.wire) :=
  (s.ι ⊗ₐ t.ι).pull (s.crop t.toSlate (r.k (s.w + t.w) _ z))

end Photo

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
