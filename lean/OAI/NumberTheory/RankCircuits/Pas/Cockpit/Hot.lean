/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Cold
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Deck

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Pas
open Igneous Igneous.Freeze
set_option synthInstance.maxSize 4096

namespace Archive
variable (z : Archive) (p : HPrime)

/-- Local hawser (spectator integer matrices inside deck matrices). -/
@[internal] def hitch (P : zMat z.Spect) : z.main.localMat p :=
  z.main.vertical p (z.k.hawser (Rest z) P)

lemma hitch_eq (P) : z.hitch p P = z.main.vertical p (z.hawser.map P) := rfl

lemma hitch_ok (P) : z.main.OkLocal (z.hitch p P) :=
  z.main.okLocal_vertical.mpr (Params.OK.integralAt (z.hawser.ok P) p)

lemma hitch_one : z.hitch p 1 = 1 := by rw [hitch_eq,z.hawser.map_one,z.main.vertical_one]

lemma hitch_mul (P Q) : z.hitch p (P*Q) = z.hitch p P * z.hitch p Q := by
  rw [hitch_eq,z.hawser.map_mul,z.main.vertical_mul,hitch_eq,hitch_eq]

lemma hitch_add (P Q) : z.hitch p (P+Q) = z.hitch p P + z.hitch p Q := by
  rw [hitch_eq,z.hawser.map_add,z.main.vertical_add,hitch_eq,hitch_eq]

lemma hitch_unit {P Q} (e : P*Q=1) : z.main.UnitLocal (z.hitch p P) :=
  ⟨z.hitch_ok _ _,_,z.hitch_ok p Q,by rw [← hitch_mul,e,hitch_one]⟩

end Archive


variable {z : Archive} (T : Torch z)

namespace Igneous.Freeze

lemma Cooled.unitLocal {p : HPrime} {u : Swarm z} (hu : Cooled p u)
    (h : TestPrime z.E p) : z.main.UnitLocal (z.main.atPrime p (T.branch u)) :=
  ⟨z.main.okLocal_atPrime.mpr (hu.integral T h),_,
   z.main.okLocal_atPrime.mpr (hu.inv.integral T h),
   by rw [← z.main.atPrime_mul,← T.branch_mul,hu.mul_inv,T.branch_one,z.main.atPrime_one]⟩

end Igneous.Freeze

namespace Pas.Deck
open HX.Obj.Iso
variable {p : HPrime} {X : z.main.H.Obj} (K : Deck z p X)


def helm : Board z.Spect X where
  seat P := K.spin (z.hitch p P)
  mount P _ := K.unit (z.hitch p P)
  seat_legal := by legal
  mount_legal := by legal

lemma seat_eq (P) : K.helm.seat P = K.spin (z.hitch p P) := rfl

@[legal] theorem legal_helm : Legal (@helm z) := by unfold helm; legal

lemma covers : K.helm.Covers (fun _ => True) where
  cheap := fun _ => trivial
  add _ _ := by rw [seat_eq,z.hitch_add,K.spin_add (z.hitch_ok ..) (z.hitch_ok ..)]; rfl
  mul _ _ := by rw [seat_eq,z.hitch_mul,K.spin_mul (z.hitch_ok ..) (z.hitch_ok ..)]; rfl
  one := by rw [seat_eq,z.hitch_one,K.spin_one]
  mount _ _ e _ := K.unit_hom (z.hitch_unit p e)

lemma fueled : K.helm.Fueled :=
  ⟨K.covers.weaken (by intros; trop) (fun _ => trivial)⟩


lemma retag_helm [PlaceAPI] (j) : (K.retag j).helm = K.helm := by
  unfold helm; congr 1
  · funext P; exact K.retag_vert ..
  · funext P Q; unfold unit
    split
    · exact hom_injective (K.retag_vert ..)
    · rfl


def wind (u : Swarm z) : X.Aut := K.unit (z.main.atPrime p (T.branch u))

@[legal] theorem legal_wind : Legal (@wind z T) := by unfold wind; legal

variable {u v : Swarm z}

lemma wind_one : K.wind T 1 = 1 := by
  rw [wind,T.branch_one,z.main.atPrime_one,K.unit_one]

lemma wind_hom (hu : Cooled p u) :
    (K.wind T u).hom = K.spin (z.main.atPrime p (T.branch u)) :=
  K.unit_hom (hu.unitLocal T K.test)

lemma wind_mul (hu : Cooled p u) (hv : Cooled p v) :
    K.wind T (u*v) = K.wind T u * K.wind T v := by
  unfold wind
  rw [T.branch_mul,z.main.atPrime_mul,K.unit_mul (hu.unitLocal T K.test) (hv.unitLocal T K.test)]

lemma wind_comm (hu : Cooled p u) (hv : Cooled p v) : Commute (K.wind T u) (K.wind T v) := by
  show _ * _ = _ * _
  rw [← K.wind_mul T hu hv,← K.wind_mul T hv hu,
    show u*v=v*u by standardize; exact mul_comm ..]

lemma wind_harmonic {P} (hu : Cooled p u) (hv : Cooled p v) (h : Harmonic P u v) :
    SemiconjBy (K.helm.seat P) (K.wind T u).hom (K.wind T v).hom := by
  show _ * _ = _ * _
  rw [seat_eq,K.wind_hom T hu,K.wind_hom T hv]

  rw [← K.spin_mul (z.hitch_ok _ _) (hu.unitLocal T K.test).1,
    ← K.spin_mul (hv.unitLocal T K.test).1 (z.hitch_ok _ _)]
  unfold Archive.hitch Params.vertical
  rw [← z.main.atPrime_mul,← z.main.atPrime_mul,T.branch_hawser P u v h]

lemma rigged : Rigged K.helm (K.wind T) where
  fuel := K.fueled
  one := K.wind_one T
  mul hu hv _ := K.wind_mul T (hu.cooled K.test) (hv.cooled K.test)
  commute hu hv := K.wind_comm T (hu.cooled K.test) (hv.cooled K.test)
  fits _ hu hv := K.wind_harmonic T (hu.cooled K.test) (hv.cooled K.test)


def gun : Dial z.Spect X := ⟨fun k => K.wind T (T.rock k), by legal⟩
def mast : Dial z.Spect X := ⟨fun k => K.wind T (uniform (T.flag k)), by legal⟩
def yaw : Dial z.Spect X := ⟨fun k => K.wind T (T.pivot k), by legal⟩

@[legal] theorem legal_gun : Legal (@gun z T) := by unfold gun; legal
@[legal] theorem legal_mast : Legal (@mast z T) := by unfold mast; legal
@[legal] theorem legal_yaw : Legal (@yaw z T) := by unfold yaw; legal

variable {m : ℕˢ} (x : HP z.Spect (HFin m))

abbrev roll (k : Steps z) := K.helm.move (K.gun T) x k
abbrev swing (w) := K.helm.glide (K.gun T) x w

@[legal] theorem legal_roll : Legal (@roll z T) := by unfold roll; legal
@[legal] theorem legal_swing : Legal (@swing z T) := by unfold swing; legal

lemma trio : Trio K.helm (K.gun T) (K.mast T) (K.yaw T) :=
  (K.rigged T).trio T _ _ _ (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)

end Pas.Deck

namespace Igneous.Freeze.Torch

lemma stub_bound (k : Steps z) : ∃ r, ∀ i, T.stub (k i) ≤ r := by
  have h : HFinite z.Spect := inferInstance
  standardize with h
  exact (fun (f : _ → ℝ) => show ∃ r, ∀ i, f i ≤ r from ⟨_,le_ciSup (Set.finite_range f).bddAbove⟩) _

lemma rock_cooled {p} (hp : TestPrime z.E p) (k) : Cooled p (T.rock k) := by
  obtain ⟨_,h⟩ := T.stub_bound k
  exact (T.rock_signal h).cooled hp

lemma flag_cooled {p} (hp : TestPrime z.E p) (k) : Cooled p (uniform (T.flag k)) := by
  obtain ⟨_,h⟩ := T.stub_bound k
  exact (T.flag_signal h).cooled hp

end Igneous.Freeze.Torch

namespace Pas.Deck
variable {p : HPrime} {X : z.main.H.Obj} (K : Deck z p X)

lemma gun_eq (k) : K.gun T k = K.wind T (T.rock k) := rfl
lemma mast_eq (k) : K.mast T k = K.wind T (uniform (T.flag k)) := rfl
lemma yaw_eq (k) : K.yaw T k = K.wind T (T.pivot k) := rfl

lemma gun_hom (k) : (K.gun T k).hom = K.spin (z.main.atPrime p (T.branch (T.rock k))) :=
  K.wind_hom T (T.rock_cooled K.test k)

lemma mast_hom (k) :
    (K.mast T k).hom = K.spin (z.main.vertical p (T.vertical (T.flag k))) := by
  rw [mast_eq,K.wind_hom T (T.flag_cooled K.test k),T.branch_uniform]


lemma retag_mast [PlaceAPI] (j) : (K.retag j).mast T = K.mast T := by
  have h (k) : (K.retag j).mast T k = K.mast T k :=
    HX.Obj.Iso.hom_injective (by rw [mast_hom,mast_hom,retag_vert])
  unfold mast; congr 1; exact funext h

lemma yaw_hom (k) : (K.yaw T k).hom = K.spin (z.main.atPrime p (T.branch (T.pivot k))) :=
  K.wind_hom T ((T.pivot_safe k).cooled K.test)

lemma gun_eq_yaw (k) : K.gun T k = K.yaw T k * K.mast T k :=
  K.wind_mul T ((T.pivot_safe k).cooled K.test) (T.flag_cooled K.test k)

lemma retag_tuned [PlaceAPI] (j) : K.helm.Tuned ((K.retag j).gun T) := by
  rw [← K.retag_helm j]
  exact ((K.retag j).trio T).gun

lemma retag_roll [PlaceAPI] (j) {m} (x : HP z.Spect (HFin m)) (k) :
    (K.retag j).roll T x k = K.helm.move ((K.retag j).gun T) x k := by
  rw [roll,K.retag_helm]

end Pas.Deck

end OAI.NumberTheory.RankCircuits
