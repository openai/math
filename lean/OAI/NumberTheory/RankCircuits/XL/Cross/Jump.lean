module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Cancel
public import OAI.NumberTheory.RankCircuits.XL.Cross.Color
public import OAI.NumberTheory.RankCircuits.XL.Auto.Symbol

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

variable (r : Primes)

abbrev Red (g : GA) (x : P) := hue r g x = ∞
abbrev Blue (g : GA) (x : P) := hue r g x ≠ ∞

variable {x y : P}

theorem red_apart {k : KA} (hx : Red r (ig k) x) (hy : Red r (ig k) y) :
    Apart x y := by
  intro γ ey ex
  have e : shade r ∞ = shade r o₀ := by
    rw [← hue_eq r (sgK γ * k), ← ey, ← ex, hue_sg, hue_sg]
    exact hy.trans hx.symm
  simp at e

/-! ## Assigning vertices

Order colors via `index`, red first. The three vertices have distinct colors,
so choose the one with smallest color. This makes the assignment cyclically
equivariant; in particular no averaging over the order-three stabilizer.
-/

namespace Vertex

def index (h : Hue r) : ℕ := OnePoint.elim h 0 (fun z => z.val + 1)

theorem index_injective : Function.Injective (index r) := by
  intro h h'
  cases h using OnePoint.rec <;> cases h' using OnePoint.rec <;> simp [index]
  exact fun e => ZMod.val_injective _ e

def tri : Set P := {∞, o₀, o₁}

theorem mem_tri : x ∈ tri ↔ x = ∞ ∨ x = o₀ ∨ x = o₁ := by simp [tri]

theorem shade_tri : tri.InjOn (shade r) := by
  intro x hx y hy
  rcases mem_tri.mp hx with rfl|rfl|rfl <;>
    rcases mem_tri.mp hy with rfl|rfl|rfl <;> simp

theorem twist_mem (h : x ∈ tri) : sgQ twist • x ∈ tri := by
  rcases mem_tri.mp h with rfl|rfl|rfl <;> simp [mem_tri]

theorem twist_onto (h : x ∈ tri) :
    ∃ y ∈ tri, sgQ twist • y = x := by
  rcases mem_tri.mp h with rfl|rfl|rfl
  · exact ⟨_, by simp [mem_tri], twist_one⟩
  · exact ⟨_, by simp [mem_tri], twist_infty⟩
  · exact ⟨_, by simp [mem_tri], twist_zero⟩

variable (k : KA)

theorem pick : ∃ x ∈ tri, ∀ y ∈ tri,
    index r (hue r (ig k) x) ≤ index r (hue r (ig k) y) :=
  tri.exists_min_image _ (by simp [tri]) ⟨∞, by simp [mem_tri]⟩

def plus : P := (pick r k).choose

theorem plus_mem : plus r k ∈ tri := (pick r k).choose_spec.1

theorem plus_min (hx : x ∈ tri) :
    index r (hue r (ig k) (plus r k)) ≤ index r (hue r (ig k) x) :=
  (pick r k).choose_spec.2 _ hx

theorem plus_eq (hx : x ∈ tri) (h : ∀ y ∈ tri,
    index r (hue r (ig k) x) ≤ index r (hue r (ig k) y)) :
    plus r k = x :=
  shade_tri r (plus_mem ..) hx ((hue_eq r k _ _).mp
    (index_injective r ((plus_min _ _ hx).antisymm (h _ (plus_mem ..)))))

theorem plus_red (hx : x ∈ tri) (h : Red r (ig k) x) : plus r k = x := by
  apply plus_eq _ _ hx
  intro y _
  rw [h]
  exact Nat.zero_le _

theorem plus_twist : plus r (sgK twist * k) = sgQ twist • plus r k := by
  apply plus_eq _ _ (twist_mem (plus_mem ..))
  intro y hy
  obtain ⟨z,hz,rfl⟩ := twist_onto hy
  rw [hue_sg, hue_sg]
  exact plus_min _ _ hz

theorem plus_shift {u : KA} (h : ig u ∈ gray r) : plus r (k * u) = plus r k := by
  apply plus_eq _ _ (plus_mem ..)
  intro y hy
  rw [map_mul, hue_shift _ h, hue_shift _ h]
  exact plus_min _ _ hy

def minus : P := (sgQ tumble)⁻¹ • plus r (sgK tumble * k)

theorem tumble_minus : sgQ tumble • minus r k = plus r (sgK tumble * k) :=
  smul_inv_smul _ _

theorem minus_red (hx : sgQ tumble • x ∈ tri) (h : Red r (ig k) x) :
    minus r k = x := by
  apply smul_left_cancel (sgQ tumble)
  rw [tumble_minus]
  exact plus_red _ _ hx ((hue_sg _ _ _ _).trans h)

theorem minus_shift {u : KA} (h : ig u ∈ gray r) : minus r (k * u) = minus r k := by
  rw [minus, ← mul_assoc, plus_shift _ _ h, minus]

end Vertex

open Vertex

/-! ## Jump expansion -/

variable (R : Type*) [Semiring R]
variable {W : Type*} [AddCommGroup W] [Module R W]

/-- Linear functional: jump across the standard edge. -/
def jump (k : KA) : Symb W →ₗ[R] W :=
  Symb.value R (ig k) (minus r k) (plus r k)

theorem jump_apply (k : KA) (s : Symb W) :
    jump r R k s = s (ig k) (minus r k) (plus r k) := rfl

theorem jump_shift (k : KA) {u : KA} (h : ig u ∈ gray r) (s : Symb W) :
    jump r R (k * u) s = jump r R k (ig u • s) := by
  rw [jump_apply, plus_shift _ _ h, minus_shift _ _ h, jump_apply, Sect.shift_apply, map_mul]

theorem jump_blue {k : KA} {s : Symb W} (h : jump r R k s ≠ 0) :
    Blue r (ig k) o₀ ∧ Blue r (ig k) ∞ := by
  constructor <;> intro e <;> apply h <;>
    rw [jump_apply, plus_red _ _ _ e, minus_red _ _ _ e, Paths.self] <;>
    simp [mem_tri]

theorem jump_full (k : KA) (hn : Red r (ig k) o₋) (hp : Red r (ig k) o₁) (s : Symb W) :
    jump r R k s = s (ig k) o₋ o₁ := by
  rw [jump_apply, plus_red _ _ _ hp, minus_red _ _ _ hn] <;> simp [mem_tri]

theorem symbol_sg {W : Type*} [AddCommGroup W]
    (s : Symb W) (γ : SG) (k : KA) (x y : P) :
    s (ig (sgK γ * k)) (sgQ γ • x) (sgQ γ • y) = s (ig k) x y := by
  rw [map_mul, ← irat_sgQ, Symb.eqv]

theorem jump_expansion (s : Symb W) (k : KA)
    (hx : Red r (ig k) x) (hy : Red r (ig k) y) :
    Totals (fun γ : SG => link (sgQ γ • x) (sgQ γ • y) o₀ ∞ •
          jump r R (sgK γ * k) s)
      ((4 : ℤ) • s (ig k) x y) := by
  rcases eq_or_ne x y with rfl|h
  · simp only [link_left_self, zero_smul, Paths.self, smul_zero]
    exact Totals.zero
  -- Potential of a triangle, measured from x.
  let F (γ : SG) := s (ig (sgK γ * k)) (sgQ γ • x) (plus r (sgK γ * k))
  have tw (γ) : F (twist * γ) = F γ := by
    dsimp only [F]
    rw [map_mul sgK, mul_assoc, map_mul sgQ, mul_smul, plus_twist, symbol_sg]
  have at_cusp (z : P) (hz : Red r (ig k) z) (γ) (e : sgQ γ • z = o₁) :
      F γ = s (ig k) x z := by
    have er : Red r (ig (sgK γ * k)) (sgQ γ • z) := (hue_sg ..).trans hz
    dsimp only [F]
    rw [plus_red _ _ _ er, symbol_sg]
    simp [mem_tri, e]
  apply (cancel h (red_apart r hx hy) tw
    (fun γ e => (at_cusp x hx γ e).trans (Paths.self ..)) (at_cusp y hy)).congr
  intro γ
  -- The difference of potentials is the jump.
  have e : F (tumble * γ) =
      s (ig (sgK γ * k)) (sgQ γ • x) (minus r (sgK γ * k)) := by
    dsimp only [F]
    rw [map_mul sgK, mul_assoc, map_mul sgQ, mul_smul, ← tumble_minus, symbol_sg]
  rw [e, jump_apply]
  dsimp only [F]
  rw [Paths.diff]

end OAI.NumberTheory.RankCircuits.XL.Cross
