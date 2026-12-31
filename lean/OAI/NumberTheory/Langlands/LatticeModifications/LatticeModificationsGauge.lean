module

public import Mathlib.Data.Matrix.Basic

/-!
# Simultaneous changes of frame

In P4 various gauge groups appear: products of linear groups indexed by a type
of factors. Here we set up notation and maps for these groups and their
matrix algebras, over a general ring.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- The matrices in all factors. -/
abbrev MatFamily (n : ℕ) (E R : Type) := E → Matrix (Fin n) (Fin n) R

/-- The product of linear groups over `R` indexed by `E`. -/
abbrev Gauge (n : ℕ) (E R : Type) [CommRing R] := E → (Matrix (Fin n) (Fin n) R)ˣ

variable {n : ℕ} {E D E' R S T : Type}
variable [CommRing R] [CommRing S] [CommRing T]

namespace MatFamily

/-- Apply a ring homomorphism to a family of matrices and shift factors. -/
def shiftMap (s : E ≃ D) (f : R →+* S) : MatFamily n E R →+* MatFamily n D S :=
  RingHom.pi fun d => f.mapMatrix.comp (Pi.evalRingHom _ (s.symm d))

/-- Apply a ring homomorphism to a family of matrices. -/
abbrev map (f : R →+* S) : MatFamily n E R →+* MatFamily n E S :=
  shiftMap (Equiv.refl E) f

lemma shiftMap_apply (s : E ≃ D) (f : R →+* S) (x : MatFamily n E R) (d : D) :
    shiftMap s f x d = f.mapMatrix (x (s.symm d)) := rfl

lemma map_apply (f : R →+* S) (x : MatFamily n E R) (e : E) :
    map f x e = f.mapMatrix (x e) := rfl

@[simp] lemma map_id_apply (x : MatFamily n E R) : map (RingHom.id R) x = x := rfl

lemma shiftMap_comp_apply (s : E ≃ D) (s' : D ≃ E') (f : R →+* S) (f' : S →+* T)
    (x : MatFamily n E R) :
    shiftMap (s.trans s') (f'.comp f) x = shiftMap s' f' (shiftMap s f x) := rfl

lemma map_comp_apply (f : R →+* S) (f' : S →+* T) (x : MatFamily n E R) :
    map (f'.comp f) x = map f' (map f x) := rfl

lemma shiftMap_injective (s : E ≃ D) {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (shiftMap (n := n) s f) := by
  intro x y h
  ext e i j
  apply hf
  exact (by simpa [shiftMap_apply] using congrArg (fun z : MatFamily n D S => z (s e) i j) h)

lemma map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map (n := n) (E := E) f) :=
  shiftMap_injective _ hf

end MatFamily

namespace Gauge

/-- Underlying family of matrices. -/
def matrix : Gauge n E R →* MatFamily n E R where
  toFun x e := (x e).val
  map_mul' _ _ := rfl
  map_one' := rfl

lemma matrix_apply (x : Gauge n E R) (e : E) : matrix x e = (x e).val := rfl

lemma matrix_injective : Function.Injective (matrix (n := n) (E := E) (R := R)) :=
  fun _ _ h => funext fun e => Units.ext (congrFun h e)

@[simp] lemma matrix_mul_matrix_inv (x : Gauge n E R) :
    matrix x * matrix (x⁻¹) = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

@[simp] lemma matrix_inv_mul_matrix (x : Gauge n E R) :
    matrix (x⁻¹) * matrix x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

/-- Construct a gauge element from a matrix family and its inverse. -/
def ofMatrix (x y : MatFamily n E R) (h : x * y = 1) (h' : y * x = 1) : Gauge n E R :=
  fun e => ⟨x e, y e, congrFun h e, congrFun h' e⟩

@[simp] lemma matrix_ofMatrix (x y : MatFamily n E R) (h h') :
    matrix (ofMatrix x y h h') = x := rfl

@[simp] lemma matrix_ofMatrix_inv (x y : MatFamily n E R) (h h') :
    matrix ((ofMatrix x y h h')⁻¹) = y := rfl

/-- Apply a ring homomorphism to a gauge element and shift factors. -/
def shiftMap (s : E ≃ D) (f : R →+* S) : Gauge n E R →* Gauge n D S :=
  MonoidHom.pi fun d =>
    (Units.map f.mapMatrix.toMonoidHom).comp (Pi.evalMonoidHom _ (s.symm d))

/-- Apply a ring homomorphism to a gauge element. -/
abbrev map (f : R →+* S) : Gauge n E R →* Gauge n E S :=
  shiftMap (Equiv.refl E) f

@[simp] lemma matrix_shiftMap (s : E ≃ D) (f : R →+* S) (x : Gauge n E R) :
    matrix (shiftMap s f x) = MatFamily.shiftMap s f (matrix x) := rfl

@[simp] lemma matrix_map (f : R →+* S) (x : Gauge n E R) :
    matrix (map f x) = MatFamily.map f (matrix x) := rfl

lemma shiftMap_apply (s : E ≃ D) (f : R →+* S) (x : Gauge n E R) (d : D) :
    shiftMap s f x d = Units.map f.mapMatrix.toMonoidHom (x (s.symm d)) := rfl

lemma map_apply (f : R →+* S) (x : Gauge n E R) (e : E) :
    map f x e = Units.map f.mapMatrix.toMonoidHom (x e) := rfl

@[simp] lemma map_id_apply (x : Gauge n E R) : map (RingHom.id R) x = x := rfl

lemma shiftMap_comp_apply (s : E ≃ D) (s' : D ≃ E') (f : R →+* S) (f' : S →+* T)
    (x : Gauge n E R) :
    shiftMap (s.trans s') (f'.comp f) x = shiftMap s' f' (shiftMap s f x) := rfl

lemma map_comp_apply (f : R →+* S) (f' : S →+* T) (x : Gauge n E R) :
    map (f'.comp f) x = map f' (map f x) := rfl

lemma shiftMap_injective (s : E ≃ D) {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (shiftMap (n := n) s f) :=
  fun _ _ h => matrix_injective (MatFamily.shiftMap_injective s hf (congrArg matrix h))

lemma map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map (n := n) (E := E) f) :=
  shiftMap_injective _ hf

end Gauge

end OAI.NumberTheory.Langlands.LatticeModifications
