module

public import OAI.NumberTheory.Langlands.WittFrobenius
public import OAI.NumberTheory.Langlands.BallMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import OAI.NumberTheory.Langlands.Witt.Laurent.Carry

/-!
# Bounded rational Witt vectors

The ring of bounded Laurent expansions over a perfect ultrametric normed ring
of characteristic p with power-multiplicative norm.

As for `Laurent`, we hide the carrier implementation to keep definitional equality cheap.
-/

noncomputable section

universe u
namespace OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]

/-- The Teichmüller digits are uniformly bounded. -/
@[expose] public def Laurent.IsBounded (x : Laurent p R) : Prop :=
  ∃ C : ℝ, ∀ i, ‖x.digit i‖ ≤ C

private theorem exists_subring :
    ∃ S : Subring (Laurent p R), ∀ x, x ∈ S ↔ x.IsBounded := by
  let S : Subring (Laurent p R) :=
    { carrier := { x | x.IsBounded }
      zero_mem' := ⟨0, fun _ => by simp⟩
      one_mem' := by
        refine ⟨1, fun i => ?_⟩
        rw [← map_one (Laurent.teich p (R := R)), Laurent.digit_teich]
        split <;> simp
      add_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨max a b, Laurent.digit_add_le (fun i => le_max_of_le_left (ha i))
          (fun i => le_max_of_le_right (hb i))⟩
      neg_mem' := by rintro x ⟨a, ha⟩; exact ⟨a, Laurent.digit_neg_le ha⟩
      mul_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a*b, Laurent.digit_mul_le ha hb⟩ }
  exact ⟨S, fun _ => Iff.rfl⟩

@[expose] public section

section
variable (p R)

/-- Data specifying the bounded Laurent ring. -/
structure BoundedModel where
  Carrier : Type u
  [ring : CommRing Carrier]
  incl : Carrier →+* Laurent p R
  inj : Function.Injective incl
  range : ∀ x, (∃ y, incl y = x) ↔ x.IsBounded

opaque boundedModel : BoundedModel p R := by
  let S := (exists_subring (p := p) (R := R)).choose
  exact { Carrier := S
          incl := S.subtype
          inj := Subtype.val_injective
          range := fun x => by
            rw [← exists_subring.choose_spec x]
            exact ⟨fun ⟨y,h⟩ => h ▸ y.2, fun hx => ⟨⟨x,hx⟩, rfl⟩⟩ }

/-- The ring of bounded Laurent expansions. -/
def Bounded := (boundedModel p R).Carrier

end

namespace Bounded

instance : CommRing (Bounded p R) := (boundedModel p R).ring

/-- Inclusion into Laurent expansions. -/
def toLaurent : Bounded p R →+* Laurent p R := (boundedModel p R).incl

lemma toLaurent_injective : Function.Injective (toLaurent : Bounded p R →+* Laurent p R) :=
  (boundedModel p R).inj

lemma isBounded (x : Bounded p R) : x.toLaurent.IsBounded :=
  ((boundedModel p R).range _).mp ⟨x, rfl⟩

/-- Lift a bounded Laurent expansion. -/
def mk (x : Laurent p R) (h : x.IsBounded) : Bounded p R :=
  (((boundedModel p R).range _).mpr h).choose

@[simp] lemma toLaurent_mk (x : Laurent p R) (h) : toLaurent (mk x h) = x :=
  (((boundedModel p R).range _).mpr h).choose_spec

instance : Nontrivial (Bounded p R) := by
  have : Nontrivial R := NormOneClass.nontrivial
  exact ⟨0, 1, fun h => by
    simpa using congrArg (toLaurent (p := p) (R := R)) h⟩

/-- Teichmüller digit. -/
def digit (x : Bounded p R) : ℤ → R := x.toLaurent.digit

lemma digit_toLaurent (x : Bounded p R) (i : ℤ) :
    x.toLaurent.digit i = x.digit i := rfl

@[simp] lemma digit_zero (i : ℤ) : (0 : Bounded p R).digit i = 0 := by simp [digit]

lemma digit_bounded (x : Bounded p R) : ∃ C : ℝ, ∀ i, ‖x.digit i‖ ≤ C :=
  x.isBounded

lemma eventually_digit_zero (x : Bounded p R) : ∃ b, ∀ i < b, x.digit i = 0 :=
  x.toLaurent.eventually_digit_zero

@[ext] lemma ext_digit {x y : Bounded p R} (h : ∀ i, x.digit i = y.digit i) : x = y :=
  toLaurent_injective (Laurent.ext_digit h)

lemma exists_digit (f : ℤ → R) (h : ∃ b, ∀ i < b, f i = 0)
    (h' : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C) :
    ∃ x : Bounded p R, ∀ i, x.digit i = f i := by
  obtain ⟨y, hy⟩ := Laurent.exists_digit (p := p) f h
  exact ⟨mk y (by simpa [Laurent.IsBounded, hy]), fun i => by simp [digit, hy]⟩

/-- Lift a ring homomorphism landing in bounded vectors. -/
def lift {A : Type*} [CommRing A] (f : A →+* Laurent p R) (hf : ∀ x, (f x).IsBounded) :
    A →+* Bounded p R where
  toFun x := mk (f x) (hf x)
  map_zero' := toLaurent_injective (by simp)
  map_one' := toLaurent_injective (by simp)
  map_add' _ _ := toLaurent_injective (by simp)
  map_mul' _ _ := toLaurent_injective (by simp)

@[simp] lemma toLaurent_lift {A : Type*} [CommRing A] (f : A →+* Laurent p R) (hf) (x : A) :
    toLaurent (lift f hf x) = f x :=
  toLaurent_mk _ (hf _)

instance : Algebra (Laurent p (unitBall R)) (Bounded p R) :=
  (lift (Laurent.map (unitBall R).subtype) (by
    intro x
    refine ⟨1, fun i => ?_⟩
    rw [Laurent.digit_map]
    exact (x.digit i).2)).toAlgebra

/-- Canonical map from rational Witt vectors of the unit ball. -/
abbrev of : Laurent p (unitBall R) →+* Bounded p R := algebraMap _ _

@[simp] lemma toLaurent_of (x : Laurent p (unitBall R)) :
    toLaurent (of x) = Laurent.map (unitBall R).subtype x :=
  toLaurent_lift _ _ _

@[simp] lemma digit_of (x : Laurent p (unitBall R)) (i : ℤ) :
    (of x).digit i = x.digit i := by simp [digit]

lemma of_injective :
    Function.Injective (of : Laurent p (unitBall R) →+* Bounded p R) := by
  intro x y h
  exact Laurent.ext_digit fun i => Subtype.ext (by rw [← digit_of, ← digit_of, h])

lemma exists_of_iff (x : Bounded p R) : (∃ y, of y = x) ↔ ∀ i, ‖x.digit i‖ ≤ 1 := by
  constructor
  · rintro ⟨y, rfl⟩ i; rw [digit_of]; exact (y.digit i).2
  · intro h
    let f (i : ℤ) : unitBall R := ⟨x.digit i, h i⟩
    obtain ⟨b,hb⟩ := x.eventually_digit_zero
    obtain ⟨y, hy⟩ := Laurent.exists_digit (p := p) f ⟨b, fun i hi => Subtype.ext (hb i hi)⟩
    exact ⟨y, ext_digit fun i => by rw [digit_of, hy]⟩

instance : Algebra ℚ_[p] (Bounded p R) :=
  (of.comp (algebraMap ℚ_[p] (Laurent p (unitBall R)))).toAlgebra

instance : IsScalarTower ℚ_[p] (Laurent p (unitBall R)) (Bounded p R) :=
  .of_algebraMap_eq' rfl

@[simp] lemma toLaurent_algebraMap (x : ℚ_[p]) :
    toLaurent (algebraMap ℚ_[p] (Bounded p R) x) = algebraMap _ _ x := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (Laurent p (unitBall R)), toLaurent_of,
    Laurent.map_algebraMap]

@[simp] lemma toLaurent_smul (a : ℚ_[p]) (x : Bounded p R) :
    toLaurent (a • x) = a • toLaurent x := by simp [Algebra.smul_def]

omit [IsUltrametricDist R] [NormOneClass R] [NormPowClass R] in
lemma teich_isBounded (x : R) : (Laurent.teich p x).IsBounded := by
  refine ⟨‖x‖, fun i => ?_⟩
  rw [Laurent.digit_teich]
  split <;> simp

variable (p) in
/-- Teichmüller lift. -/
def teich : R →*₀ Bounded p R where
  toFun x := mk (Laurent.teich p x) (teich_isBounded _)
  map_zero' := toLaurent_injective (by simp)
  map_one' := toLaurent_injective (by simp)
  map_mul' _ _ := toLaurent_injective (by simp)

@[simp] lemma toLaurent_teich (x : R) : toLaurent (teich p x) = Laurent.teich p x :=
  toLaurent_mk _ (teich_isBounded _)

@[simp] lemma digit_teich (x : R) (i : ℤ) :
    (teich p x).digit i = if i = 0 then x else 0 := by simp [digit]

@[simp] lemma of_teich (x : unitBall R) :
    of (Laurent.teich p x) = teich p x.val :=
  toLaurent_injective (by simp)

variable {S : Type*} [NormedCommRing S] [IsUltrametricDist S] [NormOneClass S]
  [NormPowClass S] [CharP S p] [PerfectRing S p]

section transport

variable {c : ℝ} (hc : 0 < c) (f : R →+* S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖ ^ c)
include hc hf

omit [IsUltrametricDist S] [NormOneClass S] [NormPowClass S] in
lemma transport_bounded (x : Bounded p R) :
    (Laurent.map f x.toLaurent).IsBounded := by
  obtain ⟨C, hC⟩ := x.isBounded
  refine ⟨C ^ c, fun i => ?_⟩
  rw [Laurent.digit_map]
  exact (hf _).trans <| Real.rpow_le_rpow (norm_nonneg _) (hC i) hc.le

variable (p) in
/-- Transport by a ring homomorphism bounded with exponent c. -/
def transport : Bounded p R →ₐ[ℚ_[p]] Bounded p S :=
  ⟨lift ((Laurent.map f).comp toLaurent) (transport_bounded hc f hf),
    fun _ => toLaurent_injective (by simp)⟩

@[simp] lemma toLaurent_transport (x : Bounded p R) :
    toLaurent (transport p hc f hf x) = Laurent.map f x.toLaurent :=
  toLaurent_lift _ (transport_bounded hc f hf) _

@[simp] lemma digit_transport (x : Bounded p R) (i : ℤ) :
    (transport p hc f hf x).digit i = f (x.digit i) := by simp [digit]

@[simp] lemma transport_teich (x : R) :
    transport p hc f hf (teich p x) = teich p (f x) :=
  toLaurent_injective (by simp)

end transport

/-- Gauss norm. Used when `0 < s`. -/
def gauss (s : ℝ) (x : Bounded p R) : ℝ :=
  ⨆ i : ℤ, (p : ℝ)^(-i) * ‖x.digit i‖ ^ s

end Bounded
end
end OAI.NumberTheory.Langlands.Witt
