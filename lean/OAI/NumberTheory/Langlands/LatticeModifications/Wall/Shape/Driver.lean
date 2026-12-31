module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EigerLand
import OAI.NumberTheory.Langlands.AG.PerfectionLocal

/-!
# Affine drivers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

namespace Shape
open scoped Matrix

@[ext]
structure Driver (S : Shape R) (A : R.Alg) where
  M : S.FlightBoard A
  b : S.FlightBag A
  unit (j) : IsUnit (M j)

namespace Driver
variable {A B C : R.Alg}

instance : One (S.Driver A) := ⟨⟨fun _ => 1, fun _ => 0, fun _ => isUnit_one⟩⟩

instance : Mul (S.Driver A) where
  mul s t := ⟨fun j => s.M j * t.M j, fun j => s.M j *ᵥ t.b j + s.b j,
    fun j => (s.unit j).mul (t.unit j)⟩

variable (s t : S.Driver A)
@[simp] lemma one_M (j) : (1:S.Driver A).M j = 1 := rfl
@[simp] lemma one_b (j) : (1:S.Driver A).b j = 0 := rfl
lemma mul_M (j) : (s*t).M j = s.M j * t.M j := rfl
lemma mul_b (j) : (s*t).b j = s.M j *ᵥ t.b j + s.b j := rfl

def rev : S.Driver A :=
  ⟨fun j => ((s.unit j).unit⁻¹: (Matrix _ _ (R.Coord A))ˣ),
   fun j => -(((s.unit j).unit⁻¹: (Matrix _ _ (R.Coord A))ˣ):Matrix _ _ (R.Coord A)) *ᵥ s.b j,
   fun _ => Units.isUnit _⟩

instance : Inv (S.Driver A) := ⟨rev⟩

instance : Group (S.Driver A) where
  mul_assoc s t u := by
    apply Driver.ext <;> funext j
    · simp only [mul_M, mul_assoc]
    · simp only [mul_M, mul_b, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
  one_mul s := by apply Driver.ext <;> funext j <;> simp [mul_M, mul_b]
  mul_one s := by apply Driver.ext <;> funext j <;> simp [mul_M, mul_b]
  inv_mul_cancel s := by
    apply Driver.ext <;> funext j
    · exact Units.inv_mul (s.unit j).unit
    · change _ + (-_) *ᵥ _ = 0
      rw [Matrix.neg_mulVec]
      exact add_neg_cancel _

def map (φ : A ⟶ B) (s : S.Driver A) : S.Driver B :=
  let f := (core.map R.p φ).hom.toRingHom
  ⟨fun j => f.mapMatrix (s.M j), fun j i => f (s.b j i), fun j => (s.unit j).map _⟩

lemma id_map : s.map (𝟙 _) = s := by
  apply Driver.ext <;> funext j
  · exact Matrix.ext fun _ _ => R.line.map_id _
  · exact funext fun _ => R.line.map_id _

lemma comp_map (φ : A ⟶ B) (ψ : B ⟶ C) : s.map (φ ≫ ψ) = (s.map φ).map ψ := by
  apply Driver.ext <;> funext j
  · exact Matrix.ext fun _ _ => R.line.map_comp ..
  · exact funext fun _ => R.line.map_comp ..

variable (φ : A ⟶ B)

lemma one_map : map φ (1 : S.Driver A) = 1 :=
  Driver.ext
    (funext fun _ => map_one (core.map R.p φ).hom.toRingHom.mapMatrix)
    (funext fun _ => funext fun _ => map_zero (core.map R.p φ).hom)

lemma mul_map : (s*t).map φ = s.map φ * t.map φ := by
  apply Driver.ext <;> funext j
  · exact map_mul (core.map R.p φ).hom.toRingHom.mapMatrix _ _
  · funext i
    change (core.map R.p φ).hom.toRingHom ((s.M j *ᵥ t.b j + s.b j) i) = _
    rw [Pi.add_apply, map_add, RingHom.map_mulVec]
    rfl

lemma map_inv : s⁻¹.map φ = (s.map φ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← mul_map, inv_mul_cancel, one_map])
end Driver

def drivers (S : Shape R) : Space R.k where
  obj := S.Driver
  map := Driver.map
  map_id := Driver.id_map
  map_comp _ _ _ := Driver.comp_map ..

namespace Animator
variable {l : ℕ∞} {A B : R.Alg}
variable {u : S.Animator l A} {hl : 0 < l} {d : R.Coord A} {q : S.inputs A}

def driver (h : u.Okay hl d q) : S.Driver A :=
  ⟨u.mat hl d, fun j => d • u.r j, h.2⟩

lemma driver_one (hl : 0 < l) (d : R.Coord A) (q : S.inputs A) :
    driver (okay_one hl d q) = 1 :=
  Driver.ext (funext fun _ => mat_one ..) (funext fun _ => smul_zero d)

lemma Mul.driver_eq {v w : S.Animator l A} (p : Mul hl d u v w)
    (hu : u.Okay hl d q) (hv : v.Okay hl d q) :
    driver (p.okay hu hv) = driver hu * driver hv :=
  Driver.ext (funext fun j => p.mat j) (funext fun j => by
    change d • w.r j = u.mat hl d j *ᵥ (d • v.r j) + d • u.r j
    rw [p.r, smul_add, Matrix.mulVec_smul])

lemma driver_map (h : u.Okay hl d q) (φ : A ⟶ B) :
    (driver h).map φ = driver (h.map φ) :=
  Driver.ext (funext fun _ => mat_map ..) (funext fun _ =>
    funext fun _ => map_mul (core.map R.p φ).hom _ _)

end Animator

instance : Space.IsPerfect R.p S.drivers where
  bijective A := by
    let φ := rootProj R.p A
    let f := core.map R.p φ
    let g := (inv f).hom.toRingHom
    have hi (x) : g (f x) = x := congrArg (fun u => u.hom x) (IsIso.hom_inv_id f)
    have hj (x) : f (g x) = x := congrArg (fun u => u.hom x) (IsIso.inv_hom_id f)
    refine Function.bijective_iff_has_inverse.mpr ⟨fun s => ⟨fun j => g.mapMatrix (s.M j),
      fun j i => g (s.b j i), fun j => (s.unit j).map _⟩, ?_, ?_⟩
    · intro s
      exact Driver.ext (funext fun _ => Matrix.ext fun _ _ => hi _)
        (funext fun _ => funext fun _ => hi _)
    · intro s
      exact Driver.ext (funext fun _ => Matrix.ext fun _ _ => hj _)
        (funext fun _ => funext fun _ => hj _)

namespace Driver
variable {A B C : R.Alg}

variable (s t : S.Driver A)

def mat (j : S.Panel) : Matrix (S.Seat j) (S.Seat j) A :=
  (core.proj R.p A).hom.toRingHom.mapMatrix (s.M j)
def vec (j : S.Panel) (i : S.Seat j) : A := core.proj R.p A (s.b j i)

@[simp] lemma mat_one (j) : (1:S.Driver A).mat j = 1 :=
  map_one (core.proj R.p A).hom.toRingHom.mapMatrix

@[simp] lemma vec_one (j) : (1:S.Driver A).vec j = 0 :=
  funext fun _ => map_zero (core.proj R.p A).hom

lemma mat_mul (j) : (s*t).mat j = s.mat j * t.mat j :=
  map_mul (core.proj R.p A).hom.toRingHom.mapMatrix _ _

lemma vec_mul (j) : (s*t).vec j = s.mat j *ᵥ t.vec j + s.vec j := by
  funext i
  change (core.proj R.p A).hom.toRingHom ((s.M j *ᵥ t.b j) i + s.b j i) = _
  rw [map_add, RingHom.map_mulVec]
  rfl

lemma mat_map (φ : A ⟶ B) (j) :
    (s.map φ).mat j = φ.hom.toRingHom.mapMatrix (s.mat j) :=
  Matrix.ext fun i k => congrArg (fun g : core R.p A ⟶ B => g (s.M j i k)) (core.map_proj R.p φ)
lemma vec_map (φ : A ⟶ B) (j) (i) : (s.map φ).vec j i = φ (s.vec j i) :=
  congrArg (fun g : core R.p A ⟶ B => g (s.b j i)) (core.map_proj R.p φ)

variable (f : Fan S)

def turn (z : S.LandVec A) : S.LandVec A :=
  landVec z.u fun j => s.mat j *ᵥ landCoord z j + z.u ^ (f.b j:ℕ) • s.vec j

@[simp] lemma turn_u (z) : (s.turn f z).u = z.u := rfl

lemma turn_landCoord (z) (j) :
    landCoord (s.turn f z) j = s.mat j *ᵥ landCoord z j + z.u ^ (f.b j:ℕ) • s.vec j :=
  funext fun _ => landCoord_vec ..

end Driver
end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
