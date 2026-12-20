module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.DualNumber

/-!
# Extending a partial derivation in characteristic zero
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


variable {K : Type} [Field K] [CharZero K]

private lemma smooth_field (F : Type) [Field F] [Algebra F K] :
    Algebra.FormallySmooth F K := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F K
  have := hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

private lemma smooth_injection (R : Type) [CommRing R] [Algebra R K]
    (h : Function.Injective (algebraMap R K)) : Algebra.FormallySmooth R K := by
  have : IsDomain R := h.isDomain _
  let : Algebra (FractionRing R) K := (IsFractionRing.lift h).toAlgebra
  have : IsScalarTower R (FractionRing R) K :=
    .of_algebraMap_eq (fun x => (IsFractionRing.lift_algebraMap h x).symm)
  have : Algebra.FormallySmooth R (FractionRing R) :=
    .of_isLocalization (nonZeroDivisors R)
  have := smooth_field (K := K) (FractionRing R)
  exact .comp _ (FractionRing R) _

/-- Nilpotent extension of a characteristic-zero field:
a subring projecting faithfully can be included in a splitting. -/
private lemma section_over
    {A : Type} [CommRing A] (p : A →+* K)
    (hp : Function.Surjective p) (hn : IsNilpotent (RingHom.ker p))
    (R : Subring A) (hi : Function.Injective (fun x : R => p x)) :
    ∃ s : K →+* A, (∀ x, p (s x) = x) ∧ ∀ y ∈ R, s (p y) = y := by
  let : Algebra R K := (p.comp R.subtype).toAlgebra
  have : Algebra.FormallySmooth R K := smooth_injection _ hi
  let f : A →ₐ[R] K := {p with commutes' := fun _ => rfl}
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R K) f hp hn
  exact ⟨g.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R K) f hp hn,
    fun y hy => g.commutes ⟨y,hy⟩⟩

open TrivSqZeroExt

theorem extend_jet {B : Type} [CommRing B]
    (j : B →+* K) (hj : Function.Injective j) (Jet : B → B → Prop)
    (zero : Jet 0 0) (one : Jet 1 0)
    (add : ∀ {x y a b}, Jet x a → Jet y b → Jet (x+y) (a+b))
    (neg : ∀ {x a}, Jet x a → Jet (-x) (-a))
    (mul : ∀ {x y a b}, Jet x a → Jet y b → Jet (x*y) (x*b + a*y))
    (uniq : ∀ {a}, Jet 0 a → a = 0) :
    ∃ δ : Derivation ℤ K K, ∀ {x a}, Jet x a → δ (j x) = j a := by
  let R : Subring (DualNumber K) :=
    { carrier := {u | ∃ x a, Jet x a ∧ fst u = j x ∧ snd u = j a}
      zero_mem' := ⟨_,_,zero,(map_zero j).symm,(map_zero j).symm⟩
      one_mem' := ⟨_,_,one,(map_one j).symm,(map_zero j).symm⟩
      add_mem' := by
        rintro _ _ ⟨x,a,h,hu,hv⟩ ⟨y,b,k,iu,iv⟩
        exact ⟨_,_,add h k, by rw [fst_add,hu,iu,map_add],
          by rw [snd_add,hv,iv,map_add]⟩
      neg_mem' := by
        rintro _ ⟨x,a,h,hu,hv⟩
        exact ⟨_,_,neg h, by rw [fst_neg,hu,map_neg], by rw [snd_neg,hv,map_neg]⟩
      mul_mem' := by
        rintro _ _ ⟨x,a,h,hu,hv⟩ ⟨y,b,k,iu,iv⟩
        exact ⟨_,_,mul h k, by rw [fst_mul,hu,iu,map_mul], by
          rw [DualNumber.snd_mul,hu,iu,hv,iv,map_add,map_mul,map_mul]⟩ }
  let p := (fstHom K K K).toRingHom
  have hp : Function.Surjective p := fun x => ⟨⟨x,0⟩, rfl⟩
  have hn : IsNilpotent (RingHom.ker p) := by
    refine ⟨2, ?_⟩
    refine (pow_two (RingHom.ker p)).trans ?_
    apply bot_unique
    apply Ideal.mul_le.mpr
    intro x hx y hy
    change fst x = 0 at hx
    change fst y = 0 at hy
    change x*y = 0
    exact TrivSqZeroExt.ext (by rw [fst_mul,hx,zero_mul,fst_zero]) (by
      rw [DualNumber.snd_mul,hx,hy,zero_mul,mul_zero,add_zero,snd_zero])
  have hi : Function.Injective ((p.comp R.subtype) : R → K) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u,x,a,h,hu,hv⟩ he
    change fst u = 0 at he
    obtain rfl : x = 0 := hj (by rw [← hu,he,map_zero])
    obtain rfl := uniq h
    exact Subtype.ext (TrivSqZeroExt.ext he (hv.trans (map_zero j)))
  obtain ⟨s,sp,sr⟩ := section_over p hp hn R hi
  change ∀ x, fst (s x) = x at sp
  let d : K →+ K :=
    { toFun := fun x => snd (s x)
      map_zero' := by rw [map_zero,snd_zero]
      map_add' := fun x y => by rw [map_add,snd_add] }
  let δ : Derivation ℤ K K :=
    { toLinearMap := d.toIntLinearMap
      map_one_eq_zero' := by
        change snd (s 1) = 0
        rw [map_one,snd_one]
      leibniz' := fun x y => by
        change snd (s (x*y)) = x * snd (s y) + y * snd (s x)
        rw [map_mul,DualNumber.snd_mul,sp,sp,mul_comm _ y] }
  exact ⟨δ, fun {x a} h => congrArg snd (sr ⟨j x,j a⟩ ⟨x,a,h,rfl,rfl⟩)⟩

end OAI.NumberTheory.RankCircuits.XL.Quasi
