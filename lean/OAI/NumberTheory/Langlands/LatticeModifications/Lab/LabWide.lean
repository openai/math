module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab

/-!
# Closed label cones and routes between label tubes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab

variable {ι κ ν : Type}

variable (L : Lab ι)

/-- Nonnegative modulo cone order. -/
def NN (y : ι → ℝ) := y ∈ closure {x | L.Pos x}

/-- Closed tube. -/
def ctube : Set (ι → ℂ) := {z | L.NN (im z)}

/-- Pure imaginary labels. -/
def ic : (ι → ℝ) →ₗ[ℝ] (ι → ℂ) := Complex.I • rc

/-- Arbitrary positive direction. -/
def unit : ι → ℝ := L.exists_pos.choose

theorem unit_pos : L.Pos L.unit := L.exists_pos.choose_spec

/-- Arbitrary point in the tube. -/
def base : ι → ℂ := ic L.unit

@[simp] theorem re_ic (y : ι → ℝ) : re (ic y) = 0 := by ext; simp [ic]
@[simp] theorem im_ic (y : ι → ℝ) : im (ic y) = y := by ext; simp [ic]

theorem base_mem : L.base ∈ L.tube := by
  change L.Pos _
  simpa [base] using L.unit_pos

/-- An affine map on the complex label variables with real linear part. -/
structure Route (ι κ : Type) where
  run : (ι → ℂ) → (κ → ℂ)
  lin : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)
  vec : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)
  move' (z w) : run (z + w) = run z + lin w
  real (x) : lin (rc x) = rc (vec x)

namespace Route

instance : CoeFun (Route ι κ) (fun _ => (ι → ℂ) → (κ → ℂ)) := ⟨run⟩

theorem move (p : Route ι κ) (z w) : p (z + w) = p z + p.lin w := p.move' z w

def id (ι : Type) : Route ι ι where
  run z := z
  lin := LinearMap.id
  vec := LinearMap.id
  move' _ _ := rfl
  real _ := rfl

def comp (q : Route κ ν) (p : Route ι κ) : Route ι ν where
  run z := q (p z)
  lin := q.lin.comp p.lin
  vec := q.vec.comp p.vec
  move' z w := by rw [p.move, q.move]; rfl
  real x := by rw [LinearMap.comp_apply, p.real, q.real]; rfl

def shift (a : ι → ℂ) : Route ι ι where
  run z := z + a
  lin := LinearMap.id
  vec := LinearMap.id
  move' _ _ := add_right_comm _ _ _
  real _ := rfl

def const (ι : Type) (b : κ → ℂ) : Route ι κ where
  run _ := b
  lin := 0
  vec := 0
  move' _ _ := by simp
  real _ := by simp

structure Safe (p : Route ι κ) (L : Lab ι) (M : Lab κ) : Prop where
  zero : p 0 ∈ M.ctube
  nn {x} : L.NN x → M.NN (p.vec x)

structure Enters (p : Route ι κ) (L : Lab ι) (M : Lab κ) : Prop extends Safe p L M where
  maps : Set.MapsTo p L.tube M.tube

end Route
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
