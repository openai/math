module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Algebra.BigOperators.Expect
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PlaneLabels

/-!
# Shifted grids

Setup and assertions about finite grids for the theta matrix
(*Arithmetic estimates* §F9, *p-adic Schanuel* appendix). Unrestricted prime-to-three levels.
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped Matrix MatrixGroups Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

structure Level where
  N : ℕ
  M : ℕ
  threeN : ¬ 3 ∣ N
  threeM : ¬ 3 ∣ M

instance (l : Level) : NeZero l.N := ⟨fun e => l.threeN (by rw [e]; exact dvd_zero _)⟩
instance (l : Level) : NeZero l.M := ⟨fun e => l.threeM (by rw [e]; exact dvd_zero _)⟩

abbrev Frame := {v : Plane (ZMod 3) // v ≠ 0}

def base : Frame := ⟨fun i => if i then 0 else 1, by
  intro h
  exact one_ne_zero (congrFun h false : (1:ZMod 3) = 0)⟩

def refract : SL(2,ℤ) →* Equiv.Perm Frame where
  toFun γ := (LPerm _ γ).subtypePerm (by
    intro v
    have h : LPerm (ZMod 3) γ 0 = 0 := by rw [LPerm_apply, Matrix.mulVec_zero]
    simpa [h] using (LPerm (ZMod 3) γ).injective.ne_iff (x := v) (y := 0))
  map_one' := Equiv.ext fun b => Subtype.ext (by simp)
  map_mul' γ δ := Equiv.ext fun b => Subtype.ext (by simp; rfl)

theorem refract_val (γ : SL(2,ℤ)) (b : Frame) :
    (refract γ b).val = LPerm _ γ b.val := rfl

def digit {n : ℕ} (a : Plane (ZMod n)) : Plane ℝ := fun i => (a i).val

def frac {n : ℕ} (a : Plane (ZMod n)) : Plane ℝ := (n:ℝ)⁻¹ • digit a

namespace Level

variable (l : Level)

abbrev S := Plane (ZMod (l.N * l.M))
abbrev F := Plane (ZMod l.M)
abbrev A := Plane (ZMod l.N)
abbrev Wire := l.A × Bool
abbrev GridCoordinate := l.F × l.Wire

def shift (b : Frame) : Plane ℝ := (l.N : ℝ) • frac b.val

def spos (P : ℝ) (s : l.S) : Plane ℝ := (P * l.M)⁻¹ • digit s

def coord (b : Frame) (f : l.F) : Plane ℝ :=
  fun i => (digit f i + Int.fract (l.M * l.shift b i)) / l.M

def starts (b : Frame) (τ : ℍ) (f : l.F) : ℂ := Z τ (l.coord b f)

def zPair : ZMod (l.N * l.M) ≃ ZMod l.M × ZMod l.N :=
  (ZMod.finEquiv _).toEquiv.symm.trans <| finProdFinEquiv.symm.trans <|
    (Equiv.prodComm ..).trans <| Equiv.prodCongr
      (ZMod.finEquiv _).toEquiv (ZMod.finEquiv _).toEquiv

def split (b : Frame) : l.S ≃ l.F × l.A :=
  (Equiv.addRight (red _ fun i => ⌊l.M * l.shift b i⌋)).trans <|
    (Equiv.piCongrRight fun _ => l.zPair).trans <|
      Equiv.arrowProdEquivProdArrow ..

def unpack (b : Frame) : l.S × Bool ≃ l.GridCoordinate :=
  (Equiv.prodCongr (l.split b) (Equiv.refl _)).trans (Equiv.prodAssoc ..)

def faceChange (b b' : Frame) (γ : SL(2,ℤ)) : Equiv.Perm l.GridCoordinate :=
  ((l.unpack b).symm.trans (Equiv.prodCongr (LPerm _ γ) (Equiv.refl _))).trans (l.unpack b')

def outMon (b : Frame) : SL(2,ℤ) →* Equiv.Perm l.GridCoordinate where
  toFun := l.faceChange b b
  map_one' := Equiv.ext fun x => by simp [faceChange]
  map_mul' γ δ := Equiv.ext fun x => by simp [faceChange]; rfl

theorem outMon_eq (b : Frame) (γ : SL(2,ℤ)) :
  l.outMon b γ = l.faceChange b b γ := rfl

/-- Fractional, integer carry for a modular coordinate change. -/
structure Carry (b b' : Frame) (γ : SL(2,ℤ)) where
  e : Equiv.Perm l.F
  t : l.F → Plane ℤ
  d : l.F → Equiv.Perm l.Wire
  eqn (f) : LPerm ℝ γ (l.coord b f) = l.coord b' (e f) + inc (t f)
  wire (f a j) : d f (a,j) = (LPerm _ γ a + red l.N (t f), j)
  pixel (f i) : l.faceChange b b' γ (f,i) = (e f, d f i)

end Level

open scoped BigOperators
open scoped Classical in
/-- Shifted grids avoid half periods; uniformity and transport formulas. -/
class Grids : Prop where
  quinary (n : ℕ) : ¬ 3 ∣ 5^n
  dyadic (n : ℕ) : ¬ 3 ∣ 2^n
  refract_level (γ : SL(2,ℤ)) (h : γ ∈ CongruenceSubgroup.Gamma 3) (b) :
    refract γ b = b
  shift_change (l : Level) (b) (γ : SL(2,ℤ)) :
    ∃ v, LPerm ℝ γ (l.shift b) =
      l.shift (refract γ b) + (l.N : ℝ) • inc v
  coord_box (l : Level) (b f i) : l.coord b f i ∈ Ico 0 1
  coord_inj (l : Level) (b) : Function.Injective (l.coord b)
  split_eq (l : Level) (b) {P : ℝ} (hP : P ≠ 0) (s) :
    ∃ v, P • l.spos P s + l.shift b =
      digit (l.split b s).2 + l.coord b (l.split b s).1 + (l.N : ℝ) • inc v
  unique (l : Level) {u u' : Plane ℝ} (hu : ∀ i, u i ∈ Ico 0 1) (hu' : ∀ i, u' i ∈ Ico 0 1)
      (a a' : l.A) (v)
      (h : digit a + u = digit a' + u' + (l.N : ℝ) • inc v) :
    a = a' ∧ u = u'
  carry (l : Level) (b b') (γ : SL(2,ℤ)) (h : refract γ b = b') :
    Nonempty (l.Carry b b' γ)
  mesh_transform (l : Level) (b) (g : (Matrix Bool Bool ℤ)ˣ) :
    ∃ b' e, ∀ f, ∃ v, (g.val.map (Int.castRingHom ℝ)) *ᵥ l.coord b f =
      l.coord b' ((e : Equiv.Perm l.F) f) + inc v

  invertible (n : ℕ) (g : (Matrix Bool Bool ℤ)ˣ) :
    IsUnit (g.val.map (Int.castRingHom (ZMod n)))
  prime_to_three (l : Level) : ¬3 ∣ 2*l.M*l.N
  denom (l : Level) (b f) : ((3:ℝ)*l.M) • l.coord b f ∈ range inc
  gap_shift (v : Plane ℝ) (n : Plane ℤ) : gap (v + inc n) = gap v
  coord_gap (l : Level) (b f) : 1 / (3*l.M) ≤ gap ((2:ℝ) • l.coord b f)
  freq_gap (l : Level) {p : l.A} (hp : p ≠ 0) : 1 / l.N ≤ gap (frac p)
  first (l : Level) (f) :
    ∃ j : ℤ, l.coord base f false = (j:ℝ) / l.M + l.N / 3 ∧
      ∀ a : ℤ, 2 * l.coord base f false ≠ a
  counts : ∃ C : ℝ, ∀ (l : Level) (b) (r : ℝ), 0 ≤ r →
    (𝔼 f, if gap ((2:ℝ) • l.coord b f) / 2 ≤ r then (1:ℝ) else 0) ≤ C * r^2 ∧
    (𝔼 p : {p : l.A // p ≠ 0}, if gap (frac p.val) ≤ r then (1:ℝ) else 0) ≤ C * r^2
  tails : ∃ C : ℝ, ∀ (l : Level) (b) (t : ℝ),
    (𝔼 f, if t ≤ -Real.log (gap ((2:ℝ) • l.coord b f) / 2)
      then (1:ℝ) else 0) ≤ C * Real.exp (-2*t) ∧
    (𝔼 p : {p : l.A // p ≠ 0}, if t ≤ -Real.log (gap (frac p.val))
      then (1:ℝ) else 0) ≤ C * Real.exp (-2*t)
  moments (n : ℕ) : ∃ C : ℝ, ∀ (l : Level) (b),
    (𝔼 f, |Real.log (gap ((2:ℝ) • l.coord b f) / 2)|^n) ≤ C ∧
    (𝔼 p : {p : l.A // p ≠ 0}, |Real.log (gap (frac p.val))|^n) ≤ C

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
