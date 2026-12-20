module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Arc
public import OAI.NumberTheory.RankCircuits.XL.Auto.Rational
public import OAI.NumberTheory.RankCircuits.XL.Auto.Principal

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)
variable (r : Primes)

abbrev Hue := OnePoint (ZMod r.val)

def chip : Kq r →* GL2 (ZMod r.val) :=
  GL2.map PadicInt.toZMod

/-! ## Projective residue -/

theorem local_transitive (u : OnePoint ℚ_[r]) :
    ∃ k : Kq r, kin r k • (∞ : OnePoint ℚ_[r]) = u := by
  cases u using OnePoint.rec with
  | infty => exact ⟨1, by simp⟩
  | coe z =>
    rcases le_or_gt ‖z‖ 1 with h|h
    · refine ⟨GL2.upper ⟨z,h⟩ * GL2.turn, ?_⟩
      simp [GL2.smul_infty]
    · have hz : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h)
      have i : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le
      exact ⟨GL2.lower ⟨_,i⟩, by simp [GL2.smul_infty, ratio, hz]⟩

private theorem compatible (k : Kq r)
    (h : kin r k • (∞ : OnePoint ℚ_[r]) = ∞) :
    chip r k • (∞ : Hue r) = ∞ := by
  have hc : k.c = 0 := by simpa [GL2.smul_infty] using h
  simp [chip, GL2.smul_infty, hc]

def residueLine (u : OnePoint ℚ_[r]) : Hue r :=
  chip r (local_transitive r u).choose • ∞

theorem residueLine_at (k : Kq r) :
    residueLine r (kin r k • (∞ : OnePoint ℚ_[r])) = chip r k • ∞ := by
  unfold residueLine
  generalize h : Exists.choose _ = k'
  have hk : kin r k' • (∞ : OnePoint ℚ_[r]) = kin r k • ∞ := by
    rw [← h]
    exact (local_transitive ..).choose_spec
  rw [← inv_smul_eq_iff, ← mul_smul, ← map_inv, ← map_mul]
  apply compatible
  rw [map_mul, map_inv, mul_smul, hk, inv_smul_smul]

@[simp] theorem residueLine_infty : residueLine r ∞ = ∞ := by
  simpa using residueLine_at r 1

theorem residueLine_smul (k : Kq r) (u : OnePoint ℚ_[r]) :
    residueLine r (kin r k • u) = chip r k • residueLine r u := by
  obtain ⟨l,rfl⟩ := local_transitive r u
  rw [residueLine_at, ← mul_smul, ← map_mul, residueLine_at, map_mul, mul_smul]

theorem residueLine_coe (z : ℤ_[r]) :
    residueLine r ((z : ℚ_[r]) : OnePoint ℚ_[r]) = (PadicInt.toZMod z : Hue r) := by
  simpa [chip, GL2.smul_infty] using residueLine_at r ((GL2.upper z : Kq r) * (GL2.turn : Kq r))

/-! ## Coloring -/

def injectLine : P → OnePoint ℚ_[r] :=
  OnePoint.map (Rat.castHom ℚ_[r])

theorem injectLine_smul (g : QG) (x : P) :
    injectLine r (g • x) = qrat r g • injectLine r x :=
  g.m.map_smul_line _ x

/-- Standard color at identity. -/
def shade (x : P) : Hue r :=
  residueLine r (injectLine r x)

@[simp] theorem shade_infty : shade r ∞ = ∞ := residueLine_infty _

theorem shade_int (z : ℤ) : shade r ((z : ℚ) : P) = ((z : ZMod r.val) : Hue r) := by
  change residueLine r (↑(((z : ℚ) : ℚ_[r]))) = _
  simpa using residueLine_coe r z

@[simp] theorem shade_zero : shade r o₀ = ((0 : ZMod r.val) : Hue r) := by
  simpa using shade_int r 0
@[simp] theorem shade_one : shade r o₁ = ((1 : ZMod r.val) : Hue r) := by
  simpa using shade_int r 1
@[simp] theorem shade_neg : shade r o₋ = ((-1 : ZMod r.val) : Hue r) := by
  simpa using shade_int r (-1)

theorem shade_surj : Function.Surjective (shade r) := by
  intro h
  cases h using OnePoint.rec with
  | infty => exact ⟨_,shade_infty r⟩
  | coe z => exact ⟨_, (shade_int r z.val).trans (by simp)⟩

/-- Coloring at an adele. -/
def hue (g : GA) (x : P) : Hue r :=
  residueLine r ((evG r g)⁻¹ • injectLine r x)

theorem hue_dep {g g' : GA} (e : evG r g = evG r g') (x : P) :
    hue r g x = hue r g' x := by rw [hue, e, hue]

/-- Simultaneous left invariance. -/
theorem hue_map (γ : QG) (g : GA) (x : P) :
    hue r (irat γ * g) (γ • x) = hue r g x := by
  simp [hue, injectLine_smul, mul_smul]

theorem hue_compact (k : KA) (x : P) :
    hue r (ig k) x = (chip r (k r))⁻¹ • shade r x := by
  rw [hue, evG_ig, ← map_inv, residueLine_smul, map_inv, shade]

theorem hue_eq (k : KA) (x y : P) :
    hue r (ig k) x = hue r (ig k) y ↔ shade r x = shade r y := by
  rw [hue_compact, hue_compact]
  exact ⟨fun e => smul_left_cancel _ e, fun e => by rw [e]⟩

theorem hue_surj (k : KA) : Function.Surjective (hue r (ig k)) := by
  intro h
  obtain ⟨x,hx⟩ := shade_surj r (chip r (k r) • h)
  exact ⟨x, by rw [hue_compact, hx, inv_smul_smul]⟩

theorem hue_sg (γ : SG) (k : KA) (x : P) :
    hue r (ig (sgK γ * k)) (sgQ γ • x) = hue r (ig k) x := by
  rw [map_mul, ← irat_sgQ, hue_map]

/-! ## Invisible translations -/

/-- Right stabilizer of the coloring. -/
def gray : Subgroup GA where
  carrier := {a | ∀ g x, hue r (g * a) x = hue r g x}
  mul_mem' ha hb g x := by rw [← mul_assoc, hb, ha]
  one_mem' g x := by rw [mul_one]
  inv_mem' {a} h g x := by rw [← h (g * _), inv_mul_cancel_right]

theorem hue_shift {a : GA} (ha : a ∈ gray r) (g : GA) (x : P) :
    hue r (g * a) x = hue r g x := ha g x

theorem mem_gray_one {a : GA} (h : evG r a = 1) : a ∈ gray r := by
  intro g x
  exact hue_dep r (by rw [map_mul, h, mul_one]) x

theorem center_gray : Subgroup.center GA ≤ gray r := by
  intro a ha g x
  obtain ⟨u,eu⟩ := (GL2.mem_center _).mp ((GA.mem_center a).mp ha r)
  rw [hue, map_mul, ← eu, mul_inv_rev, mul_smul,
    ← map_inv GL2.scalar, GL2.scalar_smul, hue]

private theorem chip_tiny {k : Kq r} (h : k ∈ Level.tiny r r) :
    chip r k = 1 := by
  have le : Level.tiny r ≤ Level.full r.val :=
    Level.full_anti (pow_ne_zero _ r.property.ne_zero) (dvd_pow_self _ (by decide))
  have := (Level.mem_full _ _).mp
    ((Level.single_mem_ka _ _ _).mpr (le r h))
  rwa [KA.res_prime, KA.single_self] at this

theorem chip_neat {k : Kq r} (h : k ∈ Level.neat r r) (z : Hue r) :
    chip r k • z = z := by
  change k ∈ Level.tiny r r ⊔ Subgroup.center _ at h
  obtain ⟨a,ha,c,hc,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp h
  obtain ⟨u,rfl⟩ := (GL2.mem_center _).mp hc
  rw [map_mul, chip_tiny _ ha, one_mul, chip, GL2.map_scalar, GL2.scalar_smul]

theorem mem_gray {a : GA} {k : Kq r}
    (e : evG r a = kin r k) (h : k ∈ Level.neat r r) :
    a ∈ gray r := by
  intro g x
  rw [hue, map_mul, e, mul_inv_rev, ← map_inv, mul_smul, residueLine_smul,
    chip_neat _ (Subgroup.inv_mem _ h), hue]

theorem neat_gray : (Level.neat r).ga ≤ gray r := by
  rintro _ ⟨k,hk,rfl⟩
  exact mem_gray _ (evG_ig ..) ((Level.mem_ka ..).mp hk r)

end OAI.NumberTheory.RankCircuits.XL.Cross
