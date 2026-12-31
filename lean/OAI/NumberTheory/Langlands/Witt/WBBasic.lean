module

public import OAI.NumberTheory.Langlands.Witt.Bounded.SupNorm
import OAI.NumberTheory.Langlands.Witt.Laurent.Fil

/-!
# Integral bounded Witt vectors

Here "integral" means in W, not W[1/p]. `WB` has the supremum norm.
-/

noncomputable section
universe u
namespace OAI.NumberTheory.Langlands.Witt
open scoped Bounded.SupNorm

variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]

local notation "L" => Laurent p (unitBall R)
local notation "A" => WittVector p (unitBall R)

private def wbSubring : Subring (Bounded p R) where
  carrier := {x | x.toLaurent.Fil 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by intro x y hx hy; rw [Set.mem_ofPred, map_add]; exact Laurent.Fil.add hx hy
  neg_mem' := by simp
  mul_mem' := by intro x y hx hy; rw [Set.mem_ofPred, map_mul]; exact Laurent.Fil.mul hx hy

@[expose] public section

section
variable (p R)

/-- Model of integral bounded Witt vectors. -/
structure WBModel where
  Carrier : Type u
  [ring : NormedCommRing Carrier]
  incl : Carrier →+* Bounded p R
  norm_incl (x) : ‖incl x‖ = ‖x‖
  range : ∀ x, (∃ y, incl y = x) ↔ ∀ i < 0, x.digit i = 0

opaque wbModel : WBModel p R := {
  Carrier := wbSubring (p := p) (R := R)
  incl := wbSubring.subtype
  norm_incl _ := rfl
  range _ := ⟨by rintro ⟨y, rfl⟩; exact y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
}

/-- The ring of Witt vectors with bounded digits. -/
def WB := (wbModel p R).Carrier

end

namespace WB

open Langlands

instance : NormedCommRing (WB p R) := (wbModel p R).ring

instance : Algebra (WB p R) (Bounded p R) := RingHom.toAlgebra (wbModel p R).incl

/-- Inclusion into Laurent bounded vectors. -/
abbrev toBounded : WB p R →+* Bounded p R := algebraMap _ _

@[simp] lemma norm_toBounded (x : WB p R) : ‖x.toBounded‖ = ‖x‖ :=
  (wbModel p R).norm_incl x

lemma isometry_toBounded : Isometry (toBounded : WB p R →+* Bounded p R) :=
  Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_toBounded]

lemma toBounded_injective : Function.Injective (toBounded : WB p R →+* Bounded p R) :=
  isometry_toBounded.injective

instance : IsUltrametricDist (WB p R) where
  dist_triangle_max x y z := by
    simpa only [isometry_toBounded.dist_eq] using
      IsUltrametricDist.dist_triangle_max x.toBounded y.toBounded z.toBounded

instance : NormOneClass (WB p R) :=
  ⟨by rw [← norm_toBounded, map_one, norm_one]⟩

instance : Nontrivial (WB p R) := NormOneClass.nontrivial

instance : NormPowClass (WB p R) :=
  ⟨fun x n => by rw [← norm_toBounded, map_pow, norm_pow_eq, norm_toBounded]⟩

instance [NormMulClass R] : NormMulClass (WB p R) :=
  ⟨fun x y => by rw [← norm_toBounded, map_mul, norm_mul, norm_toBounded, norm_toBounded]⟩

lemma exists_toBounded (x : Bounded p R) :
    (∃ y, toBounded y = x) ↔ ∀ i < 0, x.digit i = 0 :=
  (wbModel p R).range _

lemma digit_toBounded_neg (x : WB p R) : ∀ i < 0, x.toBounded.digit i = 0 :=
  (exists_toBounded _).mp ⟨x, rfl⟩

/-- Lift a bounded vector. -/
def mk (x : Bounded p R) (h : ∀ i < 0, x.digit i = 0) : WB p R :=
  ((exists_toBounded x).mpr h).choose

@[simp] lemma toBounded_mk (x : Bounded p R) (h) : toBounded (mk x h) = x :=
  ((exists_toBounded x).mpr h).choose_spec

section lift

variable {T : Type*} [CommRing T] (f : T →+* Bounded p R)
  (hf : ∀ x i, i < 0 → (f x).digit i = 0)

/-- Lift a homomorphism. -/
def lift : T →+* WB p R where
  toFun x := mk (f x) (hf x)
  map_zero' := toBounded_injective (by simp)
  map_one' := toBounded_injective (by simp)
  map_add' _ _ := toBounded_injective (by simp)
  map_mul' _ _ := toBounded_injective (by simp)

@[simp] lemma toBounded_lift (x : T) : toBounded (lift f hf x) = f x :=
  toBounded_mk _ (hf _)

end lift

lemma exists_witt_aux (x : WB p R) : ∃ y, Laurent.of y = x.toBounded.toLaurent :=
  Laurent.fil_zero_iff.mp x.digit_toBounded_neg

/-- Inclusion into Witt vectors. -/
def witt : WB p R →+* WittVector p R where
  toFun x := x.exists_witt_aux.choose
  map_zero' := Laurent.of_injective (by rw [(exists_witt_aux _).choose_spec]; simp)
  map_one' := Laurent.of_injective (by rw [(exists_witt_aux _).choose_spec]; simp)
  map_add' x y := Laurent.of_injective (by
    rw [(exists_witt_aux _).choose_spec, map_add Laurent.of, x.exists_witt_aux.choose_spec,
      y.exists_witt_aux.choose_spec]; simp)
  map_mul' x y := Laurent.of_injective (by
    rw [(exists_witt_aux _).choose_spec, map_mul Laurent.of, x.exists_witt_aux.choose_spec,
      y.exists_witt_aux.choose_spec]; simp)

lemma of_witt (x : WB p R) : Laurent.of x.witt = x.toBounded.toLaurent :=
  x.exists_witt_aux.choose_spec

lemma witt_injective : Function.Injective (witt : WB p R →+* WittVector p R) :=
  fun _ _ h => toBounded_injective <| Bounded.toLaurent_injective (by rw [← of_witt, ← of_witt, h])

/-- Teichmüller digit. -/
def digit (x : WB p R) (i : ℕ) : R := x.witt.digit i

lemma digit_witt (x : WB p R) (i : ℕ) : x.witt.digit i = x.digit i := rfl

@[simp] lemma digit_toBounded (x : WB p R) (i : ℕ) :
    x.toBounded.digit i = x.digit i := by
  rw [Bounded.digit, ← of_witt, Laurent.digit_of_nat]; rfl

@[ext] lemma ext_digit {x y : WB p R} (h : ∀ i, x.digit i = y.digit i) : x = y :=
  witt_injective (WittVector.ext_digit h)

lemma norm_le {x : WB p R} {c : ℝ} : ‖x‖ ≤ c ↔ ∀ i, ‖x.digit i‖ ≤ c := by
  rw [← norm_toBounded, Bounded.norm_le]
  constructor
  · intro h i; rw [← digit_toBounded]; exact h _
  · intro h i
    rcases lt_or_ge i 0 with hi | hi
    · rw [digit_toBounded_neg _ _ hi, norm_zero]
      exact (norm_nonneg _).trans (h 0)
    · rw [← Int.toNat_of_nonneg hi, digit_toBounded]; exact h _

lemma norm_digit_le (x : WB p R) (i : ℕ) : ‖x.digit i‖ ≤ ‖x‖ :=
  norm_le.mp le_rfl i

lemma exists_witt (x : WittVector p R) :
    (∃ y, witt y = x) ↔ ∃ c, ∀ i, ‖x.digit i‖ ≤ c := by
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨_, y.norm_digit_le⟩
  · rintro ⟨c,hc⟩
    have hb : (Laurent.of x).IsBounded := by
      refine ⟨c, fun i => ?_⟩
      rcases lt_or_ge i 0 with hi | hi
      · rw [Laurent.digit_of_neg _ hi, norm_zero]
        exact (norm_nonneg _).trans (hc 0)
      · rw [← Int.toNat_of_nonneg hi, Laurent.digit_of_nat]; exact hc _
    refine ⟨mk (Bounded.mk _ hb) (fun i hi => by simp [Bounded.digit,
      Laurent.digit_of_neg _ hi]), Laurent.of_injective ?_⟩
    rw [of_witt, toBounded_mk, Bounded.toLaurent_mk]

lemma exists_digit (f : ℕ → R) (h : ∃ c, ∀ i, ‖f i‖ ≤ c) :
    ∃ x : WB p R, ∀ i, x.digit i = f i := by
  obtain ⟨x,hx⟩ := WittVector.exists_digit (p := p) f
  obtain ⟨y,rfl⟩ := (exists_witt x).mpr (by simpa [hx])
  exact ⟨y,hx⟩

instance : Algebra A (WB p R) :=
  (lift (Bounded.of.comp Laurent.of) (fun x i hi => by
    simp [Laurent.digit_of_neg _ hi])).toAlgebra

/-- Inclusion of unit ball Witt vectors. -/
abbrev of : A →+* WB p R := algebraMap _ _

@[simp] lemma toBounded_of (x : A) : toBounded (of x) = Bounded.of (Laurent.of x) :=
  toBounded_lift _ _ _

@[simp] lemma witt_of (x : A) : witt (of x) = WittVector.map (unitBall R).subtype x :=
  Laurent.of_injective (by rw [of_witt, toBounded_of, Bounded.toLaurent_of, Laurent.map_of])

@[simp] lemma digit_of (x : A) (i : ℕ) : (of x).digit i = x.digit i := by simp [digit]

lemma norm_of_le_one (x : A) : ‖of x‖ ≤ 1 := by
  rw [← norm_toBounded, toBounded_of]
  exact Bounded.norm_of_le_one _

lemma norm_le_one_iff (x : WB p R) : ‖x‖ ≤ 1 ↔ ∃ y, of y = x := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := WittVector.exists_digit (p := p)
      (fun i => (⟨x.digit i, norm_le.mp h i⟩ : unitBall R))
    exact ⟨y,ext_digit (fun i => by rw [digit_of, hy])⟩
  · rintro ⟨y,rfl⟩; exact norm_of_le_one y

lemma of_injective : Function.Injective (of : A →+* WB p R) :=
  fun x y h => WittVector.ext_digit fun i => Subtype.ext (by rw [← digit_of, ← digit_of, h])

variable (p) in
/-- Teichmüller lift. -/
def teich : R →*₀ WB p R where
  toFun x := mk (Bounded.teich p x) (fun i hi => by simp [hi.ne])
  map_zero' := toBounded_injective (by simp)
  map_one' := toBounded_injective (by simp)
  map_mul' _ _ := toBounded_injective (by simp)

@[simp] lemma toBounded_teich (x : R) : toBounded (teich p x) = Bounded.teich p x :=
  toBounded_mk _ (fun i hi => by simp [hi.ne])

@[simp] lemma norm_teich (x : R) : ‖teich p x‖ = ‖x‖ := by
  rw [← norm_toBounded, toBounded_teich, Bounded.norm_teich]

@[simp] lemma witt_teich (x : R) : witt (teich p x) = WittVector.teichmuller p x :=
  Laurent.of_injective (by rw [of_witt, toBounded_teich, Bounded.toLaurent_teich]; rfl)


@[simp] lemma digit_teich (x : R) (i : ℕ) :
    (teich p x).digit i = if i = 0 then x else 0 := by simp [digit]

@[simp] lemma of_teichmuller (x : unitBall R) :
    of (WittVector.teichmuller p x) = teich p x.val :=
  toBounded_injective (by
    rw [toBounded_of, ← Laurent.teich_def, Bounded.of_teich, toBounded_teich])

end WB
end
end OAI.NumberTheory.Langlands.Witt
