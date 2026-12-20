module
public import OAI.NumberTheory.RankCircuits.Freeze.Keys

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys

open EC Spectral Matrix

variable {G H K L : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
  [Field K] [CharZero K]
variable (χ : Bichar G K) (A : Shift G L Unit)

open Classical in
def render (u : G → K) : Matrix L L K := A.mat χ (fun x => u x.2)

omit [CharZero K] in
theorem render_eq [DecidableEq L] (u : G → K) :
    render χ A u = A.mat χ (fun x => u x.2) := by
  rename_i d
  have e : d = Classical.typeDecidableEq _ := Subsingleton.elim ..
  subst d; rfl

variable (K) in
open Classical in
def pm (g : Equiv.Perm L) : Matrix L L K := Matrix.of fun i j => if i = g j then 1 else 0

section
omit [CharZero K]
variable (g h : Equiv.Perm L)

theorem pm_entry [DecidableEq L] (i j : L) :
    (pm K g i j : K) = if i = g j then 1 else 0 := by
  by_cases a : i = g j <;> simp [pm,a]

@[simp] theorem pm_one [DecidableEq L] : pm K 1 = (1 : Matrix L L K) := by ext; simp [pm_entry,one_apply]

variable [Fintype L]

theorem pm_col (b : Matrix L L K) (i j : L) :
    (b * pm K g) i j = b i (g j) := by
  classical
  simp [Matrix.mul_apply,pm_entry]

theorem pm_row (b : Matrix L L K) (i j : L) :
    (pm K g * b) (g i) j = b i j := by
  classical
  simp [Matrix.mul_apply,pm_entry]

theorem pm_mul : pm K (g*h) = pm K g * (pm K h : Matrix L L K) := by
  classical
  ext i j; rw [pm_col,pm_entry,pm_entry]; rfl
end

variable {χ A} {ψ : Bichar H K} {B : Shift H L Unit} (hp : χ.Perfect)
include hp

theorem render_mul [Fintype L] (u v : G → K) :
    render χ A (u*v) = render χ A u * render χ A v := by
  classical
  rw [render_eq,render_eq,render_eq, ← A.mat_mul hp]
  rfl

theorem render_wave (z : G) (g : Equiv.Perm L) (hz : ∀ i, A.go z i = g i) :
    render χ A (fun p => χ p z) = pm K g := by
  classical
  ext i j; rw [render_eq,A.wave hp,pm_entry,hz]

theorem render_restrict (hy : ψ.Perfect)
    (p : G → H) (f : H → G)
    (h : ∀ x z, ψ (p x) z = χ x (f z))
    (hs : ∀ z i, A.go (f z) i = B.go z i)
    (v : H → K) :
    render χ A (v ∘ p) = render ψ B v := by
  classical
  ext i j; rw [render_eq,render_eq]
  exact Shift.compare hp hy p f h (fun _ => rfl) (fun z => by rw [hs])

/-- Move a spatial permutation past a spectral array. -/
theorem render_pm [Fintype L] (hy : ψ.Perfect) (g : Equiv.Perm L)
    (p : G → H) (f : H → G)
    (h : ∀ x z, ψ (p x) z = χ x (f z))
    (hs : ∀ z i, B.go z (g i) = g (A.go (f z) i))
    (v : H → K) :
    render ψ B v * pm K g = pm K g * render χ A (v ∘ p) := by
  classical
  ext i j
  obtain ⟨k,rfl⟩ := g.surjective i
  rw [pm_col,pm_row,render_eq,render_eq]
  symm
  exact Shift.compare hp hy p f h (fun _ => rfl) (fun z => by rw [hs,g.injective.eq_iff])

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys
