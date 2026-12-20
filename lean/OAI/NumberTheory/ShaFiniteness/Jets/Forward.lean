module
public import OAI.NumberTheory.ShaFiniteness.Jets.Gain
public import OAI.NumberTheory.ShaFiniteness.Jets.Copy
public import OAI.NumberTheory.ShaFiniteness.Jets.Fixture
public import OAI.NumberTheory.ShaFiniteness.Jets.Arc
public import OAI.NumberTheory.ShaFiniteness.Op.PortCoeff

/-!
## Forward matrices over K (one term, before twisting)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Jet Classical

variable {K : Amb} {ι : Type*}

lemma Copy.inv [Fintype ι] [DecidableEq ι] {M : Matrix ι ι K} {N : Matrix ι ι ℂ}
    (h : Copy M N) (hu : IsUnit M) :
    Copy (Ring.inverse M) (Ring.inverse N) := by
  rw [← h.map_eq]
  change Copy _ (Ring.inverse (K.val.toRingHom.mapMatrix _))
  rw [← map_inverse _ hu]
  intro _ _; rfl

abbrev LeafMat (K : Type*) (d j k : ℕ) := Matrix (Leaf d j k) (Leaf d j k) K

namespace Fixture

variable {E : Geo} {u : Param} [NumberField K] [IsGalois ℚ K] {A : Arena E u K}
    {d j : ℕ} [NeZero d] {P : Pt}
    (F : Fixture A d)

def stem (P : Pt) (j : ℕ) : Block d j K :=
  if hj : Dyad j then copy K ((F.packet hj).center P) else 0

def spray (P : Pt) (a : Option (Arc E K)) (hj : Dyad j) (k : ℕ) :
    Block d j (Jet k ℂ) :=
  (F.packet hj).transfer (along P a k)

def forward (P : Pt) (a : Option (Arc E K)) (j k : ℕ) : LeafMat K d j k :=
  if hj : Dyad j then copy K (flat (F.spray P a hj k)) else 0

namespace Site
variable {F}
    (hp : F.Site P) (a : Option (Arc E K)) (hj : Dyad j) (k : ℕ)
include hp hj

lemma stem_copy : Copy (F.stem P j) ((F.packet hj).center P) := by
  rw [stem,dite_eq_left hj]
  exact copy_of_mem ((F.based hj).center hp.point)

lemma stem_unit : IsUnit (F.stem P j) :=
  (hp.stem_copy hj).unit ((F.packet hj).center_unit (hp.safe hj))

lemma spray_based (x y) : (F.spray P a hj k x y).Based K :=
  (F.based hj).transfer (based_along hp.point a k) x y

lemma forward_copy : Copy (F.forward P a j k) (flat (F.spray P a hj k)) := by
  rw [forward,dite_eq_left hj]
  exact copy_of_mem (flat_mem (hp.spray_based a hj k))

lemma spray_unit : IsUnit (F.spray P a hj k) :=
  (F.packet hj).transfer_unit (hp.safe hj) _

lemma forward_unit : IsUnit (F.forward P a j k) :=
  (hp.forward_copy a hj k).unit ((hp.spray_unit a hj k).map flat)

lemma forward_inv :
    Copy (Ring.inverse (F.forward P a j k)) (flat (Ring.inverse (F.spray P a hj k))) := by
  rw [map_inverse _ (hp.spray_unit a hj k)]
  exact (hp.forward_copy a hj k).inv (hp.forward_unit a hj k)

lemma forward_none (x y) : F.forward P none j k x y =
    if x.2 = y.2 then F.stem P j x.1 y.1 else 0 := by
  apply Subtype.ext
  rw [hp.forward_copy none hj k x y, flat_apply, spray, along, Packet.transfer_constantAt,
    Matrix.map_apply, algebraMap_eq, toe_con_apply]
  split
  · exact (hp.stem_copy hj _ _).symm
  · rfl

end Site

lemma stem_zero (hj : Dyad j) : F.stem 0 j = 1 := by
  have h := F.zero.stem_copy hj
  rw [Packet.center_zero] at h
  exact h.unique Copy.one

end Fixture
end OAI.NumberTheory.ShaFiniteness.Jets
