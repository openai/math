module

public import OAI.NumberTheory.Langlands.Meter.Categorical
public import OAI.NumberTheory.Langlands.OfCategoryIndependent
public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
public import OAI.Probability.Langlands.Amal.Sections

/-!
# Placements and projectors on categorical wire labels
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal.Projectors

open NumberTheory.Langlands

open scoped Ac
open Meter

variable {A B : Ac.{0}}
  [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
  {X Y : A}
  {G : Type} [MeasurableSpace G]

abbrev Stamp (X : A) (G : Type) [MeasurableSpace G] := (WireSys.ofCategory A).Label X G

abbrev prism (m : Stamp X G) : Set G → Mor X X := Meter.proj m

variable (m : Stamp X G)

theorem prism_ext {m n : Stamp X G} (h : ∀ D, MeasurableSet D → prism m D = prism n D) :
    m = n := by
  refine Meter.ext fun D hd => ?_
  exact (Meter.proj_range m D).symm.trans
    ((congrArg Mor.range (h D hd)).trans (Meter.proj_range n D))

theorem iso_via (e : IsoA X Y) : m.iso e = m.via e :=
  Meter.ext fun _ _ => rfl

theorem cyl_left (Y : A) : m.cyl Y = m.onLeft (Sb.pair X Y) :=
  Meter.ext fun _ _ => rfl

theorem lcyl_right (Y : A) : m.lcyl Y = m.onRight (Sb.pair Y X) :=
  Meter.ext fun _ _ => TensorPP.ofCategory_lcyl ..

theorem prism_iso (e : IsoA X Y) (D) :
    prism (m.iso e) D = e.inv ≫ₐ prism m D ≫ₐ e.hom := by
  rw [iso_via]
  exact m.proj_push_iso ..

theorem prism_cyl (Y : A) (D) : prism (m.cyl Y) D = prism m D ▷ₐ Y := by
  rw [cyl_left]
  exact m.proj_onLeft ..

theorem prism_lcyl (Y : A) (D) : prism (m.lcyl Y) D = Y ◁ₐ prism m D := by
  rw [lcyl_right]
  exact m.proj_onRight ..

variable (j : TFun A B) (hj : j.toAF.Scales 1)

abbrev send (m : Stamp X G) : Stamp (j X) G :=
  m.push (hj.rankHom X)

theorem prism_send (D) : prism (send j hj m) D = j.map (prism m D) :=
  m.proj_push hj D

theorem pair_via (m : Stamp (X ⊗ₒ Y) G) :
    mapPair j hj m = (m.push (hj.rankHom _)).via (j.mul X Y).symm :=
  iso_via ..

theorem pair_cyl (Y : A) :
    mapPair j hj (m.cyl Y) = (send j hj m).cyl (j Y) := by
  rw [pair_via, cyl_left, cyl_left, push_onLeft, via_via_symm]

theorem pair_lcyl (Y : A) :
    mapPair j hj (m.lcyl Y) = (send j hj m).lcyl (j Y) := by
  rw [pair_via, lcyl_right, lcyl_right, push_onRight, via_via_symm]

end OAI.Probability.Langlands.Amal.Projectors

