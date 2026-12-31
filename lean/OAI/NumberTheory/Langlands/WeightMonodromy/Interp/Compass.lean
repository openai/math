module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Dial

/-!
# Rotating through a finite compass

The modes are axes: suppress address dependence in mode 0 (dummy).
Real modes have the same address law at a single pixel; the calibration
couples them at different pixels. The resulting basis, with bounded
determinant valuation even after common rotation, can be approximated on
a fixed finite palette of colors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open GaloisReciprocity Block

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

namespace Input

variable (X : Input p)

/-- Activation gate in a mode. -/
def mode (j : X.Axis) {R : Type*} [Zero R] (x : R) : R :=
  if j = 0 then 0 else x

@[simp] theorem mode_zero {R : Type*} [Zero R] (x : R) : X.mode 0 x = 0 := ite_eq_left rfl

@[simp] theorem mode_succ {R : Type*} [Zero R] (x : R) (i : X.Index) :
    X.mode i.succ x = x := ite_eq_right (Fin.succ_ne_zero i)

/-- Calibration address offsets. -/
def offset : Side → X.Axis → AbsGal ℚ
  | .low => Fin.cons 1 X.key.g
  | .high => Fin.cons 1 X.key.h

def element : Side → AbsGal ℚ → AbsGal ℚ
  | .low => (·⁻¹)
  | .high => id

def basis (s : Side) (k : AbsGal ℚ) : Matrix X.Axis X.Axis ℤ_[p] :=
  Matrix.of fun i => Fin.cons 1
    (X.mode i (X.vector s (element s (k * X.offset s i))))

@[simp] lemma basis_head (s k i) : X.basis s k i 0 = 1 := rfl
@[simp] lemma basis_entry (s k i) (j : X.Index) :
    X.basis s k i j.succ = X.mode i (X.vector s (element s (k * X.offset s i))) j :=
  rfl

lemma basis_det (s k) : (X.basis s k).det ∣ (p : ℤ_[p])^X.key.d := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp
  have e : (X.basis s k).submatrix Fin.succ Fin.succ = Bi.table (X.coeff s) X.ρ
      (fun i => element s (k * X.offset s i.succ)) := by
    ext i j
    rw [Matrix.submatrix_apply,basis_entry,mode_succ]
    rfl
  rw [e]
  cases s
  · exact X.key.low k
  · exact X.key.high k

/-- Compass at a precision. -/
def grid (m : ℕ) (s : Side) (k : AbsGal ℚ) : Matrix X.Axis X.Axis (D p m) :=
  (X.basis s k).map (PadicInt.toZModPow m)

lemma grid_det (m s k) : (X.grid m s k).det ∣ (p : D p m)^X.key.d := by
  have := map_dvd (PadicInt.toZModPow m) (X.basis_det s k)
  rw [RingHom.map_det,map_pow,map_natCast] at this
  exact this

abbrev Color := Matrix X.Axis X.Axis (D p (X.key.d+1))

def shade (s : Side) (k : AbsGal ℚ) : X.Color := X.grid _ s k

def matchmaker (s : Side) (c : X.Color) : AbsGal ℚ :=
  Classical.epsilon fun a => X.shade s a = c

/-- Same color implies closeness over every finite residue ring. -/
lemma match_dvd (m s k i j) :
    (p : D p m)^(X.key.d+1) ∣
      X.grid m s k i j - X.grid m s (X.matchmaker s (X.shade s k)) i j := by
  let a := X.matchmaker s (X.shade s k)
  have e : X.shade s k = X.shade s a := (Classical.epsilon_spec
    (show ∃ b, X.shade s b = X.shade s k from ⟨k,rfl⟩)).symm
  have d : (p : ℤ_[p])^(X.key.d+1) ∣ X.basis s k i j - X.basis s a i j := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero]
    exact congrArg (fun f => f i j) e
  have := map_dvd (PadicInt.toZModPow m) d
  rw [map_pow,map_sub,map_natCast] at this
  exact this

def row (m : ℕ) (s : Side) (k : AbsGal ℚ) (i : X.Axis) : X.V m :=
  fun j => X.grid m s k i j.succ

lemma grid_head (m s k i) : X.grid m s k i 0 = 1 := by
  simp [grid]

lemma red_row {n m : ℕ} (h : n ≤ m) (s k i j) :
    red h (X.row m s k i j) = X.row n s k i j :=
  PadicInt.cast_toZModPow _ _ h _

end Input

namespace Cartridge
open Tiles

variable {X : Input p} {m : ℕ} {Q K : ℝ} {d : ℕ}

def direction (c : Cartridge X m) (s : Side) (b : Band) (j : X.Axis) (i : (c.pix s b).pane) :
    X.V m :=
  X.mode j (c.line s b i)

lemma Valid.adapt {c : Cartridge X m} (h : c.Valid Q K d) (s : Side) {b : Band} (hb : b.Good) :
    ∃ g : X.Axis → c.L.K.G, (∀ j, g j ∈ c.L.D.H) ∧
      ∀ (z : c.L.K.Z), ∃ k : AbsGal ℚ,
        ∀ j i, ((c.pix s b).shape i).thick (z * (1,g j)) ≠ 0 →
          c.direction s b j i = X.row m s k j := by
  choose g hg using fun j => h.surj ((X.ρ.level m).proj (X.offset s j))
  refine ⟨g, fun j => by rw [h.all]; trivial, fun z => ?_⟩
  obtain ⟨k,hk⟩ := (X.ρ.level m).surjective_proj (c.proj z.2)
  refine ⟨k, fun j i thick => ?_⟩
  have wire : (c.wire s b i)⁻¹ =
      (X.ρ.level m).proj (Input.element s (k * X.offset s j)) := by
    rw [Cartridge.wire.eq_def,h.label _ hb _ _ thick,Prod.snd_mul,map_mul,hg, ← hk, ← map_mul]
    cases s <;> simp [Input.element]
  funext a
  rw [direction,line,wire,Input.row,Input.grid,Matrix.map_apply,Input.basis_entry]
  unfold Input.mode
  split
  · simp
  · exact X.dir_proj ..

end Cartridge

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
