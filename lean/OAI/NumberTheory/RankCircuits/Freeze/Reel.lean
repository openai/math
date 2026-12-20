module
public import OAI.NumberTheory.RankCircuits.Freeze.Keys

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys

open EC Spectral Matrix

variable {E : Env}

variable (J : Job E)

abbrev Ax := Grid J.d
abbrev End := Grid J.d →+ Grid J.d
abbrev Aut := AddAut (Grid J.d)

def braid (f : End J) (x : Pad J) : Pad J := f ∘ x

/-- Permutations involved in insertion. `pitch` is **negative**
shear. -/
structure Reel (L : Type*) where
  hor : Pad J → Equiv.Perm L
  ver : Pad J → Equiv.Perm L
  pitch : End J → Equiv.Perm L
  spin : Aut J → Equiv.Perm L
  hor_add : ∀ x y, hor (x+y) = hor x * hor y
  ver_add : ∀ x y, ver (x+y) = ver x * ver y
  pitch_add : ∀ f g, pitch (f+g) = pitch f * pitch g
  spin_add : ∀ a b, spin (a+b) = spin a * spin b
  ver_hor : ∀ x y, Commute (ver x) (hor y)
  ver_pitch : ∀ x f, Commute (ver x) (pitch f)
  ver_spin : ∀ x a, Commute (ver x) (spin a)
  hor_pitch : ∀ x f,
    hor x * pitch f = pitch f * ver (braid J f x) * hor x
  spin_hor : ∀ a x, spin a * hor x =
    hor (braid J a.toAddMonoidHom x) * spin a
  pitch_spin : ∀ f a, pitch f * spin a = spin a * pitch (f.comp a.toAddMonoidHom)

def adjust (y : Fin E.r → Z) (σ : J.Gal) : Pad J :=
  fun i => J.drift σ (pr (y i))

theorem adjust_mul (y : Fin E.r → Z) (σ τ : J.Gal) :
    adjust J y (σ*τ) = braid J (J.strain σ).toAddMonoidHom (adjust J y τ) + adjust J y σ := by
  funext i
  change J.drift (σ*τ) _ = J.strain σ (J.drift τ _) + J.drift σ _
  by_cases h : pr (y i) ∈ E.level J.d
  · exact J.drift_mul σ τ h
  · simp [Job.drift,h]

namespace Reel

variable {J} {L : Type*} (R : Reel J L)

@[simp] theorem hor_zero : R.hor 0 = 1 := by simpa using R.hor_add 0 0
@[simp] theorem ver_zero : R.ver 0 = 1 := by simpa using R.ver_add 0 0
@[simp] theorem pitch_zero : R.pitch 0 = 1 := by simpa using R.pitch_add 0 0
@[simp] theorem spin_zero : R.spin 0 = 1 := by simpa using R.spin_add 0 0

/-- The action used in `Keys`. -/
def raw (p : Board J) : Equiv.Perm L :=
  R.pitch (shear J p) * R.ver (pad J p)

theorem raw_add (p q : Board J) : R.raw (p+q) = R.raw p * R.raw q := by
  rw [raw,shear_add,pad_add,pitch_add,ver_add,raw,raw]
  rw [mul_assoc _ (R.ver _), (R.ver_pitch ..).left_comm, mul_assoc]

@[simp] theorem raw_zero : R.raw 0 = 1 := by simp [raw]

def action : Action J L where
  go p := R.raw p
  color _ := ()
  zero := by simp
  add _ _ _ := by rw [raw_add]; rfl
  inv _ _ := rfl

variable (y : Fin E.r → Z)

/-- Horizontal basis placement corrected by torsion. -/
def place (σ : J.Gal) : Equiv.Perm L :=
  R.spin (J.strain σ) * R.hor (adjust J y σ⁻¹)

theorem place_mul (σ τ : J.Gal) :
    R.place y (σ*τ) = R.place y σ * R.place y τ := by
  have undo (x : Pad J) : braid J (J.strain τ).toAddMonoidHom
      (braid J (J.strain τ⁻¹).toAddMonoidHom x) = x := by
    funext i
    rw [J.strain_inv]
    exact (J.strain τ).apply_symm_apply _
  rw [place,_root_.mul_inv_rev,adjust_mul,hor_add,J.strain_mul,spin_add,mul_assoc,
    ← mul_assoc (R.spin (J.strain τ)), spin_hor, undo]
  simp [place, mul_assoc]

@[simp] theorem place_one : R.place y 1 = 1 := by simpa using R.place_mul y 1 1

@[simp] theorem place_inv (σ : J.Gal) : R.place y σ⁻¹ = (R.place y σ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right; rw [← place_mul]; simp

theorem ver_place (x : Pad J) (σ : J.Gal) : Commute (R.ver x) (R.place y σ) :=
  (R.ver_spin _ _).mul_right (R.ver_hor _ _)

def slope (π : J.Gal) (j : ℤ) : Equiv.Perm L :=
  R.pitch (j • (J.strain π).toAddMonoidHom)

theorem raw_gauge (σ : J.Gal) (j : ℤ) :
    R.raw (j • gauge J y σ) = R.slope σ⁻¹ j * R.ver (j • adjust J y σ⁻¹) := by
  rw [raw,shear_zsmul,pad_zsmul,gauge,shear_join,pad_join]; rfl

/-- Gauge is the conjugate of the simple shear by corrected placement. -/
theorem raw_gauge_place (σ : J.Gal) (j : ℤ) :
    R.raw (j • gauge J y σ) * R.place y σ = R.place y σ * R.slope 1 j := by
  have spinSlide : R.slope σ⁻¹ j * R.spin (J.strain σ) =
      R.spin (J.strain σ) * R.slope 1 j := by
    rw [slope,pitch_spin,slope]
    congr 2; apply AddMonoidHom.ext; intro x
    change j • J.strain σ⁻¹ (J.strain σ x) = j • J.strain 1 x
    rw [show J.strain 1 x = x by rw [J.strain_one]; rfl, J.strain_inv,
      show (-J.strain σ) (J.strain σ x) = x from (J.strain σ).symm_apply_apply _]
  rw [raw_gauge,place,mul_assoc,(R.ver_spin ..).left_comm, ← mul_assoc,spinSlide]
  have b (x : Pad J) : braid J (j • (J.strain 1).toAddMonoidHom) x = j • x := by
    rw [J.strain_one]; rfl
  symm; rw [mul_assoc, slope, hor_pitch,b]
  simp only [mul_assoc]

/-- Same gauge, transported back by placement at a relative branch π.
In particular the transport is independent of σ. -/
theorem raw_gauge_relative (σ π : J.Gal) (j : ℤ) :
    R.raw (j • gauge J y σ) * R.place y (σ*π) =
    R.place y (σ*π) * (R.slope π j * R.ver (j • adjust J y π)) := by
  have h := R.raw_gauge_place y π⁻¹ j
  rw [raw_gauge,inv_inv,place_inv] at h
  rw [place_mul, ← mul_assoc, raw_gauge_place]
  rw [mul_assoc,mul_assoc]; congr 1
  rw [mul_inv_eq_iff_eq_mul, mul_assoc] at h
  rw [h,mul_inv_cancel_left]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys.Reel
