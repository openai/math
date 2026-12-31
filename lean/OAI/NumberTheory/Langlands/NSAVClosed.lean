module

public import OAI.NumberTheory.Langlands.UFrame.Module
public import OAI.NumberTheory.Langlands.VClosed.VClosed
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Ring homs on ultrapowers
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.UFrame

variable {I : Type*} (U : UFrame I) {R S : Type*}
variable [CommRing R] [CommRing S]

/-- Quotient map as a ring hom. -/
def clsHom : (I → R) →+* U.H R where
  toFun := U.cls
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp, ultra_rule]
lemma clsHom_apply (x : I → R) : U.clsHom x = U.cls x := rfl

lemma clsHom_surjective : Function.Surjective (U.clsHom (R := R)) :=
  fun x => ⟨x.rep, x.cls_rep⟩

def mapHom (f : R →+* S) : U.H R →+* U.H S where
  toFun := U.map (fun _ => f)
  map_add' x y := by ultra with i; exact map_add f ..
  map_mul' x y := by ultra with i; exact map_mul f ..
  map_zero' := by ultra with i; exact map_zero f
  map_one' := by ultra with i; exact map_one f

@[simp, ultra_rule]
lemma mapHom_cls (f : R →+* S) (x : I → R) :
    U.mapHom f (U.cls x) = U.cls (fun i => f (x i)) := rfl

/-- External algebra. Not an instance: as with `StdScalar`, shouldn't activate at
an external type defeq a germ type itself. -/
abbrev externalAlg (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] : Algebra R (U.H S) where
  smul r := U.map (fun _ => (r • ·))
  algebraMap := U.stdHom.comp (algebraMap R S)
  commutes' r x := mul_comm ..
  smul_def' r x := by
    change U.map (fun _ => (r • ·)) x = U.std (algebraMap R S r) * x
    ultra with i
    exact Algebra.smul_def ..

end OAI.NumberTheory.Langlands.UFrame

/-! # Characteristic on ultrapowers -/

namespace OAI.NumberTheory.Langlands.UFrame

variable {I : Type*} (U : UFrame I) {R : Type*} [CommRing R]

instance (p : ℕ) [CharP R p] : CharP (U.H R) p where
  cast_eq_zero_iff n := by
    rw [← map_natCast (U.stdHom (R := R)), ← CharP.cast_eq_zero_iff R]
    exact U.std_injective.eq_iff

instance (p : ℕ) [ExpChar R p] : ExpChar (U.H R) p := by
  cases ‹ExpChar R p› with
  | zero => exact .zero
  | prime hp => exact .prime hp

instance (p : ℕ) [ExpChar R p] [PerfectRing R p] : PerfectRing (U.H R) p where
  bijective_frobenius := by
    simp only [Function.Bijective, Function.Injective, Function.Surjective]
    ultra with i
    exact PerfectRing.bijective_frobenius

end OAI.NumberTheory.Langlands.UFrame

/-! # Ultrapower of VClosed -/

namespace OAI.NumberTheory.Langlands.UFrame

open Polynomial

universe u

variable {I : Type*} (U : UFrame I)

instance {K : Type*} [Field K] [IsAlgClosed K] : IsAlgClosed (U.H K) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  obtain ⟨q, rfl, hd, hq⟩ := lifts_and_degree_eq_and_monic (f := U.clsHom)
    (map_surjective _ U.clsHom_surjective p) hp
  have hpos : 0 < q.degree := by rw [hd]; exact hi.degree_pos
  choose x hx using fun i => IsAlgClosed.exists_root (q.map (Pi.evalRingHom _ i))
    (by rw [hq.degree_map]; exact hpos.ne')
  have hx' : q.eval x = 0 := by
    funext i
    change (Pi.evalRingHom (fun _ : I => K) i) (q.eval x) = 0
    rw [← eval_map_apply]
    exact hx i
  exact ⟨_, by rw [eval_map_apply U.clsHom x, hx', map_zero]⟩

instance {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R] : ValuationRing (U.H R) where
  cond' a b := by ultra with i; exact ValuationRing.cond ..


private abbrev germAlgebra (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] :
    Algebra (U.H R) (U.H K) where
  algebraMap := U.mapHom (algebraMap R K)
  commutes' r x := mul_comm ..
  smul_def' r x := by ultra with i; exact Algebra.smul_def ..

lemma _root_.OAI.NumberTheory.Langlands.VClosed.ultra {I : Type u} (U : UFrame I) {R : Type u} [CommRing R]
    (h : VClosed R) : VClosed (U.H R) := by
  have := h.domain
  have := h.valuation
  have := h.algClosed
  let K := FractionRing R
  let := U.germAlgebra R K
  have : FaithfulSMul (U.H R) (U.H K) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro x y
    change U.mapHom (algebraMap R K) _ = U.mapHom (algebraMap R K) _ → _
    ultra with i
    exact fun h => IsFractionRing.injective _ _ h
  have : IsFractionRing (U.H R) (U.H K) := by
    apply IsFractionRing.of_field
    intro z
    change ∃ x y, z = U.mapHom (algebraMap R K) x / U.mapHom (algebraMap R K) y
    ultra with i
    obtain ⟨x,y,_,he⟩ := IsFractionRing.div_surjective R (z.rep i)
    exact ⟨x,y,he.symm⟩
  exact VClosed.of_frac (U.H K)

end OAI.NumberTheory.Langlands.UFrame
