module

import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import OAI.NumberTheory.Transcendence.Modularity.EC.Isogeny

/-!
# Stalk points and local coordinates

We reason locally on the elliptic curve by means of the universal
point with support a given scheme point. At a rational point the
displacement from the constant point has parameter generating the
maximal ideal.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {k : Type} [Field k]
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- A specialization of points by a ring map. -/
def SpecTo (E : EC k) (i : k →+* R) (x : (E.map i).Pt)
    (j : k →+* S) (y : (E.map j).Pt) (h : R →+* S) : Prop :=
  (E.lift i x).map h = E.lift j y

namespace SpecTo

variable {E : EC k} {i : k →+* R} {x : (E.map i).Pt}
  {j : k →+* S} {y : (E.map j).Pt} {h : R →+* S}
  (e : E.SpecTo i x j y h)

lemma map (i : k →+* R) (x : (E.map i).Pt) (h : R →+* S) :
    E.SpecTo i x (h.comp i) (x.map h) h :=
  E.map_lift ..

lemma map_iff {y : (E.map (h.comp i)).Pt} :
    E.SpecTo i x (h.comp i) y h ↔ x.map h = y := by
  rw [SpecTo, E.map_lift]
  exact (E.lift_injective (h.comp i)).eq_iff

lemma const (P : E.Pt) (e : h.comp i = j) :
    E.SpecTo i (P.map i) j (P.map j) h := by
  subst j; exact map_iff.mpr (P.map_map i h)

include e

lemma base : h.comp i = j := by
  have hp := congrArg E.scheme.π.pt e
  simp at hp
  exact Function.LeftInverse.injective Sp.pre_map (congrArg (·.hom) hp)

lemma trans {ℓ : k →+* T} {z : (E.map ℓ).Pt} {g : S →+* T}
    (d : E.SpecTo j y ℓ z g) : E.SpecTo i x ℓ z (g.comp h) := by
  rw [SpecTo, ← Scheme.pt.map_map, e]
  exact d

lemma sub {x' : (E.map i).Pt} {y' : (E.map j).Pt}
    (d : E.SpecTo i x' j y' h) : E.SpecTo i (x-x') j (y-y') h := by
  obtain rfl := e.base
  rw [map_iff] at *
  subst y y'
  exact Pt.map_sub ..

lemma add {x' : (E.map i).Pt} {y' : (E.map j).Pt}
    (d : E.SpecTo i x' j y' h) : E.SpecTo i (x+x') j (y+y') h := by
  obtain rfl := e.base
  rw [map_iff] at *
  subst y y'
  exact Pt.map_add ..

@[elab_as_elim] lemma elim {motive : (k' : k →+* S) → (E.map k').Pt → Prop}
    (d : motive (h.comp i) (x.map h)) : motive j y := by
  obtain rfl := e.base
  obtain rfl := map_iff.mp e
  exact d

lemma act {F : EC k} (f : E.Hom F) :
    F.SpecTo i (f.act i x) j (f.act j y) h :=
  e.elim (map_iff.mpr (f.act_map ..).symm)

lemma aff (hx : x.IsAff) : y.IsAff := e.elim (hx.map _)

lemma aff_iff [IsLocalRing R] [IsLocalRing S] [IsLocalHom h] : y.IsAff ↔ x.IsAff :=
  e.elim (Pt.isAff_map_iff _)

lemma t (hx : x.AtY) : h x.t = y.t := e.elim (hx.t_map _).symm

lemma zero_iff [IsLocalRing R] (hx : ¬ x.IsAff) :
    y = 0 ↔ h x.t = 0 := e.elim (Pt.map_zero_iff hx _)

end SpecTo


variable (E : EC k)

/-- Support of a local point. -/
def atPt [IsLocalRing R] (i : k →+* R) (x : (E.map i).Pt) : E.scheme.X :=
  (E.lift i x).support

lemma atPt_map [IsLocalRing R] [IsLocalRing S] (h : R →+* S) [IsLocalHom h]
    (i : k →+* R) (x : (E.map i).Pt) :
    E.atPt (h.comp i) (x.map h) = E.atPt i x := by
  simp [atPt, ← E.map_lift, Scheme.pt.support_map]

section

variable (x : E.scheme.X)

def stalkBase : k →+* E.scheme.X.Os x := (E.exists_lift (E.scheme.X.ptOs x)).choose

def stalkPt : (E.map (E.stalkBase x)).Pt :=
  (E.exists_lift (E.scheme.X.ptOs x)).choose_spec.choose

lemma lift_stalkPt :
    E.lift _ (E.stalkPt x) = E.scheme.X.ptOs x :=
  (E.exists_lift _).choose_spec.choose_spec

lemma atPt_stalkPt : E.atPt _ (E.stalkPt x) = x := by
  simp [atPt, lift_stalkPt]

lemma spec_unique {i : k →+* R} {y : (E.map i).Pt} {h g}
    (eh : E.SpecTo _ (E.stalkPt x) i y h) (eg : E.SpecTo _ (E.stalkPt x) i y g) : h = g := by
  rw [SpecTo, E.lift_stalkPt] at eh eg
  exact Scheme.ptOs_map_injective x (eh.trans eg.symm)

lemma spec_stalk [IsLocalRing R] {i : k →+* R} {y : (E.map i).Pt}
    (h : E.atPt i y = x) :
    E.SpecTo _ (E.stalkPt x) i y ((E.lift i y).evalOs' x h) := by
  rw [SpecTo, E.lift_stalkPt]
  exact Scheme.pt.ptOs_map_evalOs' ..

end

open IsLocalRing

lemma Pt.residue_zero_iff {R : Type} [CommRing R] [IsLocalRing R] {F : EC R} (x : F.Pt) :
    x.map (residue R) = 0 ↔ ¬ x.IsAff := by
  rw [← Pt.isAff_map_iff (residue R), Pt.isAff_iff, not_not]

variable {E}

namespace Pt

variable (P : E.Pt)

def center : E.scheme.X := E.atPt (RingHom.id k) P

abbrev O := E.scheme.X.Os P.center
abbrev inc := E.stalkBase P.center
abbrev localPt := E.stalkPt P.center
abbrev delta := P.localPt - P.map P.inc

def reduce : P.O →+* k := (E.lift (RingHom.id k) P).evalOs

instance : IsLocalHom P.reduce := inferInstanceAs (IsLocalHom (E.lift (RingHom.id k) P).evalOs)

lemma spec_reduce : E.SpecTo P.inc P.localPt (RingHom.id k) P P.reduce :=
  E.spec_stalk _ rfl

lemma delta_spec {i : k →+* R} {y : (E.map i).Pt} {h : P.O →+* R}
    (e : E.SpecTo P.inc P.localPt i y h) :
    E.SpecTo P.inc P.delta i (y - P.map i) h :=
  e.sub (.const P e.base)

lemma delta_reduce : E.SpecTo P.inc P.delta (RingHom.id k) 0 P.reduce := by
  have h := P.delta_spec P.spec_reduce
  erw [Pt.map_id, sub_self] at h
  exact h

lemma delta_na : ¬ P.delta.IsAff := fun e => not_isAff_zero (P.delta_reduce.aff e)

lemma delta_y : P.delta.AtY := Pt.atY_of_not P.delta_na

lemma spec_const (i : k →+* R) :
    E.SpecTo P.inc P.localPt i (P.map i) (i.comp P.reduce) :=
  P.spec_reduce.trans (.map _ _ i)

lemma factor_reduce {i : k →+* R} {h : P.O →+* R}
    (e : E.SpecTo P.inc P.localPt i (P.map i) h) :
    h = i.comp P.reduce :=
  E.spec_unique P.center e (P.spec_const i)

def param : P.O := P.delta.t

lemma ker_reduce : RingHom.ker P.reduce = maximalIdeal P.O :=
  ker_eq_maximalIdeal _ (fun x => ⟨P.inc x, RingHom.congr_fun P.spec_reduce.base x⟩)

lemma quot_test (I : Ideal P.O)
    (h : P.localPt.map (Ideal.Quotient.mk I) = P.map ((Ideal.Quotient.mk I).comp P.inc)) :
    maximalIdeal P.O ≤ I := by
  rw [← P.ker_reduce]
  have e := P.factor_reduce (SpecTo.map_iff.mpr h)
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((RingHom.congr_fun e x).trans
    (by rw [RingHom.comp_apply, RingHom.mem_ker.mp hx, _root_.map_zero]))

lemma span_param : Ideal.span {P.param} = maximalIdeal P.O := by
  apply le_antisymm
  · rw [← P.ker_reduce, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact (P.delta_reduce.zero_iff P.delta_na).mp rfl
  · apply P.quot_test
    erw [← sub_eq_zero]
    exact ((P.delta_spec (SpecTo.map ..)).zero_iff P.delta_na).mpr
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self P.param))


def mark : E.scheme.X.pt k := E.lift (RingHom.id k) P

lemma mark_over : P.mark.hom ≫ E.scheme.π = 𝟙 _ := by
  erw [← Scheme.pt.hom_pt, mark, E.π_lift]
  exact Sp.map_id

instance : IsClosedImmersion P.mark.hom := by
  have : IsClosedImmersion (P.mark.hom ≫ E.scheme.π) := by rw [P.mark_over]; infer_instance
  exact IsClosedImmersion.of_comp _ E.scheme.π

lemma closed_center : IsClosed ({P.center} : Set E.scheme.X) := by
  let p : Sp k := closedPoint k
  have h := P.mark.hom.isClosedEmbedding.isClosedMap ({p} : Set (Sp k)) (by
    rw [Set.eq_univ_of_forall (fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _))]
    exact isClosed_univ)
  rw [Set.image_singleton] at h
  exact h

lemma ne_generic : P.center ≠ E.generic :=
  fun e => not_closed_generic (e ▸ P.closed_center)

end Pt

instance (E : EC k) (x : E.scheme.X) : IsDomain (E.scheme.X.Os x) := by
  have := E.scheme.π.isRegularLocalRing x
  exact IsRegularLocalRing.isDomain _

namespace Pt

variable (P : E.Pt)

instance : IsDiscreteValuationRing P.O := by
  refine ⟨fun h => ?_⟩
  have e : Order.coheight P.center = 0 := by
    rw [← Scheme.height_maximalIdeal_os, h, Ideal.height_bot]
  have sp := Scheme.le_iff_specializes.mp ((Order.coheight_eq_zero.mp e) (E.le_generic P.center))
  exact P.ne_generic.symm (sp.mem_closed P.closed_center rfl)


lemma param_irr : Irreducible P.param :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr P.span_param.symm

lemma atPt_map_const [IsLocalRing R] (i : k →+* R) :
    E.atPt i (P.map i) = P.center :=
  E.atPt_map i (RingHom.id k) P

lemma center_iff [IsLocalRing R] (i : k →+* R) (y : (E.map i).Pt) :
    E.atPt i y = P.center ↔ ¬ (y - P.map i).IsAff := by
  constructor
  · intro h
    have e := P.delta_spec (E.spec_stalk _ h)
    have localHom (z : E.scheme.X) (eq : (E.lift i y).support = z) :
        IsLocalHom ((E.lift i y).evalOs' z eq) := by
      subst z
      rw [Scheme.pt.evalOs'_rfl]
      infer_instance
    have := localHom P.center h
    exact e.aff_iff.not.mpr P.delta_na
  · intro ha
    have eq := (Pt.residue_zero_iff _).mpr ha
    rw [Pt.map_sub, sub_eq_zero, Pt.map_map] at eq
    rw [← E.atPt_map (residue R) i y, eq, P.atPt_map_const]


lemma zero_center_iff [IsLocalRing R] (i : k →+* R) (y : (E.map i).Pt) :
    E.atPt i y = (0 : E.Pt).center ↔ ¬ y.IsAff := by
  rw [Pt.center_iff, Pt.map_zero, sub_zero]

lemma center_injective : Function.Injective (Pt.center (E := E)) := by
  intro p q h
  have ne := (q.center_iff (RingHom.id k) p).mp h
  erw [Pt.isAff_iff, not_not, sub_eq_zero, Pt.map_id] at ne
  exact ne

end Pt

namespace Hom

variable {F : EC k}

lemma mor_atPt [IsLocalRing R] (f : E.Hom F) (i : k →+* R) (x : (E.map i).Pt) :
    f.mor.hom (E.atPt i x) = F.atPt i (f.act i x) := by
  rw [atPt, atPt, lift_act]
  rfl

lemma mor_center (f : E.Hom F) (P : E.Pt) :
    f.mor.hom P.center = (f.pt P).center := f.mor_atPt _ _

lemma act_na [IsLocalRing R] (f : E.Hom F) (i : k →+* R) (x : (E.map i).Pt)
    (h : ¬ x.IsAff) : ¬ (f.act i x).IsAff := by
  rw [← Pt.zero_center_iff, ← mor_atPt, (Pt.zero_center_iff _ _).mpr h, mor_center,
    _root_.map_zero]

end Hom


lemma exists_center [IsAlgClosed k] (x : E.scheme.X) (hx : x ≠ E.generic) :
    ∃ P : E.Pt, P.center = x := by
  let p : E.scheme.X.pt k := ⟨pointOfClosedPoint E.scheme.π x (closed hx)⟩
  have hp : E.scheme.π.pt p = Sp.pt (RingHom.id k) :=
    Scheme.pt.ext ((pointOfClosedPoint_comp ..).trans Sp.map_id.symm)
  obtain ⟨P,hP⟩ := E.lift_surj (RingHom.id k) p hp
  refine ⟨P, ?_⟩
  change (E.lift (RingHom.id k) P).support = x
  rw [hP]
  exact pointOfClosedPoint_apply ..


/-! ### Local multiplicity -/
namespace Hom

variable {F : EC k}

lemma spec_stalk_map (f : E.Hom F) (x : E.scheme.X) (y : F.scheme.X) (h : f.mor.hom x = y) :
    F.SpecTo _ (F.stalkPt y) _ (f.act _ (E.stalkPt x)) (f.mor.hom.mapOs' x y h) := by
  subst y
  rw [SpecTo, F.lift_stalkPt, lift_act, E.lift_stalkPt, Scheme.Hom.mapOs'_rfl]
  exact (Scheme.pt_ptOs ..).symm

def localPull (f : E.Hom F) (P : E.Pt) : (f.pt P).O →+* P.O :=
  f.mor.hom.mapOs' _ _ (f.mor_center P)

lemma pull_injective {f : E.Hom F} (hf : f ≠ 0) (P : E.Pt) :
    Function.Injective (f.localPull P) := by
  have := (finite_flat hf).2
  have h (y) (e : f.mor.hom P.center = y) :
      Function.Injective (f.mor.hom.mapOs' _ _ e) := by
    subst y
    exact (f.mor.hom.faithfullyFlat_mapOs _).injective
  exact h _ _

lemma pull_spec (f : E.Hom F) (P : E.Pt) :
    F.SpecTo _ (f.pt P).delta _ (f.act _ P.delta) (f.localPull P) := by
  rw [show P.delta = _ from (rfl : P.delta = P.localPt - P.map P.inc), _root_.map_sub, ← f.map_pt]
  exact (f.pt P).delta_spec (spec_stalk_map ..)


lemma pull_param (f : E.Hom F) (P : E.Pt) :
    f.localPull P (f.pt P).param = (f.act _ P.delta).t :=
  (f.pull_spec P).t (f.pt P).delta_y

lemma exists_mult {f : E.Hom F} (hf : f ≠ 0) (P : E.Pt) :
    ∃ n, Associated (f.act _ P.delta).t (P.param ^ n) := by
  rw [← pull_param]
  exact IsDiscreteValuationRing.associated_pow_irreducible
    ((map_ne_zero_iff _ (pull_injective hf P)).mpr (f.pt P).param_irr.ne_zero) P.param_irr

open Classical in
def ram (f : E.Hom F) : ℕ :=
  if hf : f ≠ 0 then (exists_mult hf 0).choose else 0

/-- Local multiplicity measured on near-zero points, including nilpotent tests. -/
lemma act_ram {f : E.Hom F} (hf : f ≠ 0) [IsLocalRing R] (i : k →+* R)
    (x : (E.map i).Pt) (hx : ¬ x.IsAff) :
    Associated (f.act i x).t (x.t ^ f.ram) := by
  let P : E.Pt := 0
  have he : E.atPt i x = P.center := (Pt.zero_center_iff ..).mpr hx
  let q := (E.lift i x).evalOs' P.center he
  have e : E.SpecTo _ P.delta i x q := by
    simpa [P, Pt.map_zero] using! P.delta_spec (E.spec_stalk _ he)

  have ha : (f.act _ P.delta).AtY := Pt.atY_of_not (f.act_na _ _ P.delta_na)
  rw [← (e.act f).t ha, ← e.t P.delta_y, ← _root_.map_pow, ram, dite_eq_left hf]
  exact (exists_mult hf P).choose_spec.map q

lemma pull_ram {f : E.Hom F} (hf : f ≠ 0) (P : E.Pt) :
    Associated (f.localPull P (f.pt P).param) (P.param ^ f.ram) := by
  rw [pull_param]
  exact act_ram hf _ _ P.delta_na

lemma act_zero_iff {f : E.Hom F} (hf : f ≠ 0) [IsLocalRing R] (i : k →+* R)
    (x : (E.map i).Pt) (hx : ¬ x.IsAff) :
    f.act i x = 0 ↔ x.t ^ f.ram = 0 := by
  have he := Pt.map_zero_iff (f.act_na i x hx) (RingHom.id _)
  rw [Pt.map_id, RingHom.id_apply] at he
  exact he.trans (act_ram hf i x hx).eq_zero_iff

lemma ram_pos {f : E.Hom F} (hf : f ≠ 0) : 0 < f.ram := by
  have h := (act_zero_iff hf (RingHom.id k) 0 Pt.not_isAff_zero).mp (_root_.map_zero _)
  apply Nat.pos_of_ne_zero
  intro he
  simp [he] at h

end Hom

end OAI.NumberTheory.Transcendence.Modularity.EC
