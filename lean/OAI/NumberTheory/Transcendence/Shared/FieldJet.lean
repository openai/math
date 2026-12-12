module

public import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import OAI.NumberTheory.Transcendence.Shared.Smooth

/-!
# Dual number sections over characteristic zero fields

Field and universe generalization of private `exists_section` in
OAI.NumberTheory.Transcendence.Groups.Tangent.Field (incorporates OAI method; Apache 2.0,
see OAI.NumberTheory.Transcendence.Shared.FieldDerivation for provenance).
-/

namespace OAI.NumberTheory.Transcendence.FieldJet

open Function TrivSqZeroExt
open scoped DualNumber

variable {F R : Type*} [Field F] [CharZero F] [CommRing R]

theorem smooth [Algebra R F] (h : Injective (algebraMap R F)) :
    Algebra.FormallySmooth R F := by
  have : IsDomain R := h.isDomain _
  let L := FractionRing R
  let : Algebra L F := (IsFractionRing.lift h).toAlgebra
  have : IsScalarTower R L F := .of_algebraMap_eq' (RingHom.ext fun x =>
    (IsFractionRing.lift_algebraMap h _).symm)
  have : Algebra.FormallySmooth R L := .of_isLocalization (nonZeroDivisors R)
  have := formallySmooth_charZero L F
  exact .comp R L F

public theorem exists_section (p : R →+* F) (hi : Injective p)
    (q : R →+* F[ε]) (hq : ∀ a, (q a).fst = p a) :
    ∃ f : F →+* F[ε], (∀ a, (f a).fst = a) ∧ ∀ a, f (p a) = q a := by
  let : Algebra R F := p.toAlgebra
  let : Algebra R F[ε] := q.toAlgebra
  have := smooth hi
  let π : F[ε] →ₐ[R] F :=
    { (fstHom F F F).toRingHom with commutes' := hq }
  have hπ : Surjective π := fun x => ⟨(x,0), rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, kerIdeal_sq F F⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R F) π hπ hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ hn, f.commutes⟩

public theorem exists_section_of_subring (S : Subring F[ε])
    (h : ∀ b ∈ S, b.fst = 0 → b = 0) :
    ∃ f : F →+* F[ε], (∀ a, (f a).fst = a) ∧ ∀ b ∈ S, f b.fst = b := by
  let p := (fstHom F F F).toRingHom.comp S.subtype
  have hi : Injective p := (injective_iff_map_eq_zero p).mpr (fun b hb =>
    Subtype.ext (h b b.2 hb))
  obtain ⟨f, hf, hf'⟩ := exists_section p hi S.subtype fun _ => rfl
  exact ⟨f, hf, fun b hb => hf' ⟨b, hb⟩⟩

end OAI.NumberTheory.Transcendence.FieldJet
