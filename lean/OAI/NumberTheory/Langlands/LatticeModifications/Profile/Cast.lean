module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Aiming
public import OAI.NumberTheory.Langlands.FlagPoint.Split
public import OAI.NumberTheory.Langlands.LatticeModifications.Columns.Columns
import OAI.NumberTheory.Langlands.IsBCBasis

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

set_option autoImplicit false

open Mosaic Module

variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

abbrev Pose (P : Profile n E) (a : Mosaic P.word) (R : Type) [CommRing R] :=
  a.Bases R × (∀ i : P.Aux, Mat (P.dim i + 1) R)

abbrev Cast (P : Profile n E) (a : Mosaic P.word) (R : Type) [CommRing R] :=
  (∀ b : a.Block, FlagPoint R (Fin n → R) b.val.wt) ×
  (∀ i : P.Aux, QuotientPoint R (Fin (P.dim i + 1) → R) 1)

namespace Auditorium

def row (f : A →+* B) : (Fin n → A) →ₛₗ[f] Fin n → B where
  toFun x := f ∘ x
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_mul _ _ _

lemma rowBC (f : A →+* B) : IsBC (row (n := n) f) := by
  refine IsBC.of_basis (Pi.basisFun ..) (Pi.basisFun ..) ?_
  intro i
  ext
  simp [row, Pi.single_apply, apply_ite f]

abbrev rail (g : Mat n A) : (Fin n → A) →ₗ[A] Fin n → A :=
  (Columns.lin g).toLinearMap

lemma railBC (g : Mat n A) : IsBC (rail g) := IsBC.equiv _

lemma rail_one : rail (1 : Mat n A) = LinearMap.id := by
  rw [rail, map_one]
  rfl

lemma rail_mul (g h : Mat n A) : rail (g*h) = (rail g).comp (rail h) := by
  rw [rail, map_mul]
  rfl

lemma rail_square (f : A →+* B) (g : Mat n A) :
    (row f).comp (rail g) = (rail (send f g)).comp (row f) :=
  LinearMap.ext fun x => funext (f.map_mulVec g.val x)

def staff (g : Mat n A) : Basis (Fin n) A (Fin n → A) :=
  (Pi.basisFun A (Fin n)).map (Columns.lin g)

lemma staff_apply (g : Mat n A) (i) : staff g i = g.val.col i := by
  simp [staff, Columns.lin_apply, Matrix.mulVec_single]

lemma staff_send (f : A →+* B) (g : Mat n A) (i) :
    row f (staff g i) = staff (send f g) i := by
  rw [staff_apply, staff_apply]
  rfl

lemma staff_mul (g h : Mat n A) (i) : rail g (staff h i) = staff (g*h) i := by
  rw [staff_apply, staff_apply]
  rfl

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N]

def wing (b : Basis (Fin (n+1)) A M) : QuotientPoint A M 1 where
  kernel := Submodule.span A (b '' {i | i ≠ 0})
  hasRank := by simpa using hasRank_quot_span_basis b {i | i ≠ 0}

lemma map_wing {f : A →+* B} {F : M →ₛₗ[f] N} (hf : IsBC F)
    (b : Basis (Fin (n+1)) A M) (c : Basis (Fin (n+1)) B N)
    (h : ∀ i, F (b i) = c i) :
    QuotientPoint.map hf (wing b) = wing c :=
  QuotientPoint.ext (spanMap_span_image h _)

end Auditorium
open Auditorium

def Pose.map (f : A →+* B) : P.Pose a A →* P.Pose a B :=
  (a.sendBases f).prodMap (.pi fun i => (send f).comp (Pi.evalMonoidHom _ i))

def Cast.map (f : A →+* B) (x : P.Cast a A) : P.Cast a B :=
  (fun b => FlagPoint.map (rowBC f) (x.1 b), fun i => QuotientPoint.map (rowBC f) (x.2 i))

def Cast.slide (p : P.Pose a A) (x : P.Cast a A) : P.Cast a A :=
  (fun b => FlagPoint.map (railBC (p.1 b)) (x.1 b),
   fun i => QuotientPoint.map (railBC (p.2 i)) (x.2 i))

def Pose.cast (l : a.Levels) (p : P.Pose a A) : P.Cast a A :=
  (fun b => FlagPoint.split (staff (p.1 b)) (l b), fun i => wing (staff (p.2 i)))

lemma Pose.map_id (p : P.Pose a A) : Pose.map (.id A) p = p := rfl

lemma Pose.map_comp (g : A →+* B) (f : R →+* A) (p : P.Pose a R) :
    Pose.map (g.comp f) p = Pose.map g (Pose.map f p) := rfl

lemma Pose.map_cast (l : a.Levels) (f : A →+* B) (p : P.Pose a A) :
    Cast.map f (Pose.cast l p) = Pose.cast l (Pose.map f p) :=
  Prod.ext (funext fun b => FlagPoint.map_split _ _ (rowBC _) _ (staff_send f (p.1 b)))
    (funext fun i => map_wing (rowBC _) _ _ (staff_send f (p.2 i)))

lemma Pose.cast_mul (l : a.Levels) (p q : P.Pose a A) :
    Pose.cast l (p*q) = Cast.slide p (Pose.cast l q) := by
  symm
  exact Prod.ext (funext fun b => FlagPoint.map_split _ _ (railBC _) _ (staff_mul (p.1 b) (q.1 b)))
    (funext fun i => map_wing (railBC _) _ _ (staff_mul (p.2 i) (q.2 i)))

lemma Cast.map_id (x : P.Cast a A) : Cast.map (.id A) x = x :=
  Prod.ext (funext fun b => FlagPoint.map_id (x.1 b)) (funext fun i => QuotientPoint.map_id (x.2 i))

lemma Cast.map_comp (g : A →+* B) (f : R →+* A) (x : P.Cast a R) :
    Cast.map (g.comp f) x = Cast.map g (Cast.map f x) :=
  letI : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  Prod.ext (funext fun b => FlagPoint.map_comp (rowBC g) (rowBC f) (x.1 b))
    (funext fun i => QuotientPoint.map_comp (rowBC g) (rowBC f) (x.2 i))

lemma Cast.ext {x y : P.Cast a A}
    (main : ∀ b v, (x.1 b).F v = (y.1 b).F v)
    (aux : ∀ i, (x.2 i).kernel = (y.2 i).kernel) :
    x = y :=
  Prod.ext (funext fun b => FlagPoint.ext (funext (main b))) (funext fun i => QuotientPoint.ext (aux i))

lemma Cast.slide_one (x : P.Cast a A) : Cast.slide 1 x = x := by
  apply Cast.ext
  · intro b v
    change spanMap (rail 1) ((x.1 b).F v) = _
    rw [rail_one, spanMap_id]
  · intro i
    change spanMap (rail 1) (x.2 i).kernel = _
    rw [rail_one, spanMap_id]

lemma Cast.slide_mul (p q : P.Pose a A) (x : P.Cast a A) :
    Cast.slide (p*q) x = Cast.slide p (Cast.slide q x) := by
  apply Cast.ext
  · intro b v
    change spanMap (rail (p.1 b * q.1 b)) ((x.1 b).F v) = _
    rw [rail_mul, spanMap_comp]
    rfl
  · intro i
    change spanMap (rail (p.2 i * q.2 i)) (x.2 i).kernel = _
    rw [rail_mul, spanMap_comp]
    rfl

lemma Cast.map_slide (f : A →+* B) (p : P.Pose a A) (x : P.Cast a A) :
    Cast.map f (Cast.slide p x) = Cast.slide (Pose.map f p) (Cast.map f x) := by
  apply Cast.ext
  · intro b v
    change spanMap (row f) (spanMap (rail (p.1 b)) ((x.1 b).F v)) = _
    rw [← spanMap_comp, rail_square, spanMap_comp]
    rfl
  · intro i
    change spanMap (row f) (spanMap (rail (p.2 i)) (x.2 i).kernel) = _
    rw [← spanMap_comp, rail_square, spanMap_comp]
    rfl
