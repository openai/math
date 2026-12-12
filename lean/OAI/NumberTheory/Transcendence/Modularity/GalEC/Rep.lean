module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Tate
public import OAI.NumberTheory.Transcendence.Modularity.Galois
public import Mathlib.LinearAlgebra.Trace

/-!
# Elliptic representation on Tate module
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open Module

section
variable {R S R' S' : Type} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    (E : EC R) (p : Nat.Primes)

lemma mapToTate_congr {F : EC S} {i i' : R →+* S} (e : i = i') (h h') :
    E.mapToTate p i (E' := F) h = E.mapToTate p i' h' := by subst i'; rfl

lemma mapToTate_sq {F : EC S} {E' : EC R'} {i : R →+* S} {j : R →+* R'}
    {F' : EC S'} {j' : S →+* S'} {i' : R' →+* S'}
    (e : j'.comp i = i'.comp j) (h h' g g') (x) :
    F.mapToTate p j' (E' := F') g' (E.mapToTate p i h x) =
      E'.mapToTate p i' h' (E.mapToTate p j g x) := by
  rw [mapToTate_mapToTate, mapToTate_mapToTate]
  congr 2

variable [Algebra R S]

lemma map_map_gal (g : S ≃ₐ[R] S) :
    (E.map (algebraMap R S)).map g.toRingHom = E.map (algebraMap R S) :=
  congrArg E.map (show g.toRingHom.comp (algebraMap R S) = algebraMap R S from RingHom.ext g.commutes)

/-- Galois representation on Tate module. -/
def galTate : (S ≃ₐ[R] S) →* Module.End ℤ_[p] ((E.map (algebraMap R S)).Tate p) where
  toFun g := mapToTate _ p g.toRingHom (map_map_gal E g)
  map_one' := LinearMap.ext fun _ => mapToTate_id ..
  map_mul' g h := LinearMap.ext fun x =>
    (mapToTate_mapToTate _ p _ (map_map_gal E h) _ (map_map_gal E g) x).symm

lemma galTate_def (g : S ≃ₐ[R] S) :
    E.galTate p g = (E.map (algebraMap R S)).mapToTate p g.toRingHom (map_map_gal E g) :=
  rfl

@[simp] lemma galTate_ev (g : S ≃ₐ[R] S) (x) (n) :
    (E.galTate p g x).ev n = (x.ev n).mapTo g.toRingHom (map_map_gal E g) := rfl

def trTate (g : S ≃ₐ[R] S) : ℤ_[p] := LinearMap.trace ℤ_[p] _ (E.galTate p g)

end

open Arith

variable (E : EC ℚ) (p : Nat.Primes)

abbrev Frame := Basis (Fin 2) ℤ_[p] ((E.map (algebraMap ℚ qbar)).Tate p)

variable {p} (b : E.Frame p)

/-- Framed Galois representation. -/
def rho : GR GQ ℤ_[p] :=
  ((LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp (E.galTate p)).toHomUnits

lemma rho_val (g) :
    (E.rho b g).val = LinearMap.toMatrix b b (E.galTate p g) := rfl

lemma rho_tr (g) :
    (E.rho b).tr g = E.trTate p g :=
  (LinearMap.trace_eq_matrix_trace ℤ_[p] b (E.galTate p g)).symm

lemma rho_det (g) :
    ((E.rho b).det g).val = LinearMap.det (E.galTate p g) :=
  LinearMap.det_toMatrix b (E.galTate p g)

lemma rho_eq_one (g : GQ) (h : E.galTate p g = 1) : E.rho b g = 1 :=
  Units.ext (by rw [rho_val, h, LinearMap.toMatrix_one]; rfl)

end OAI.NumberTheory.Transcendence.Modularity.EC
