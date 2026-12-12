module

public import OAI.NumberTheory.Transcendence.Exponential.Lift.Drive

/-!
# Arithmetic commands and positional scaling

The input to the arithmetic construction, besides the drive, is a
tap vector `u : T → qbar`. In X we use the row components of `u`
to shear. The exponent positional gauge then supplies the desired
exponential factor; any mismatch with the target link must be
accounted for by the accuracy estimates later.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker

set_option synthInstance.maxSize 1024

variable (P : Config)


section Flat

variable (d : P.Addr)

/-- Scalar grading parameter. -/
def signal := Complex.exp P.s.β ^ P.pos d

def grad (m : ℕ) : Coord (P.State m) (P.State m) ℂ :=
  Instructions.flat P.s.β P.wt (P.pos d)

def level : Matrix P.L.Reg P.L.Reg ℂ := P.L.book.scale (P.signal d) ⊗ₖ 1

variable {m : ℕ}

lemma grad_mat :
    (P.grad d m).mat = blockDiagonal fun _ => P.level d := by
  ext ⟨⟨u,t⟩,s⟩ ⟨⟨v,t'⟩,s'⟩
  simp only [grad, Instructions.flat, level, Book.scale_eq, signal, diagonal_apply, wt,
    blockDiagonal_apply, kroneckerMap_apply, one_apply, Prod.mk.injEq]
  by_cases h : s = s'
  · by_cases he : t = t' <;> simp [h, he]
  · simp [h]

lemma level_hBlock (A) :
    P.level d * P.L.hBlock A = P.L.hBlock A * P.level d := by
  rw [level, hBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_H]

lemma level_yBlock (v) :
    P.level d * P.L.yBlock v = P.L.yBlock v * P.level d := by
  rw [level, yBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_Y]

lemma level_xBlock (p z r) :
    P.level d * P.L.xBlock p z r = P.L.xBlock p z (P.signal d • r) * P.level d := by
  rw [level, xBlock, xBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_X,
    kronecker_smul, Matrix.one_mul, Matrix.mul_one]

lemma grad_wire (S : P.L.System) (c a) :
    (P.grad d m).change (P.grad d m) (S.wire c a) = S.wire c a := by
  rw [Coord.change_eq_iff_comm, grad_mat]
  refine block_ext fun t s => ?_
  rw [blockAt_mul_blockDiagonal, blockAt_blockDiagonal_mul, System.blockAt_wire]
  split_ifs
  · rw [Matrix.mul_smul, Matrix.smul_mul, System.HB, level_hBlock]
  · rw [Matrix.zero_mul, Matrix.mul_zero]

lemma grad_Y (S : P.L.System) (F y) :
    (P.grad d m).change (P.grad d m) (S.Y F y) = S.Y F y := by
  rw [Coord.change_eq_iff_comm, grad_mat, System.Y_eq, route_mul_blockDiagonal,
    blockDiagonal_mul_route, System.YB, level_yBlock]

lemma grad_X (p dx r) :
    (P.grad d m).change (P.grad d m) (P.L.rawX p dx r) =
      P.L.rawX p dx (P.signal d • r) := by
  rw [Coord.change_eq_iff_comm, grad_mat, rawX, rawX, route_mul_blockDiagonal,
    blockDiagonal_mul_route]
  simp_rw [level_xBlock]

end Flat

section Readout
variable {R S : Type*} [CommRing R] [CommRing S]

def readX (u : P.T → R) (d : P.Addr) (a : d.Arg) (b : Bool) : P.L.Shear R :=
  P.L.sense u * castZ[R] (P.dirX d a b)

lemma map_readX (u d a b) (φ : R →+* S) :
    (P.readX u d a b).map φ = P.readX (φ ∘ u) d a b := by
  have es : (P.L.sense u).map φ = P.L.sense (φ ∘ u) := by
    ext; simp [Layout.sense, apply_ite φ]
  have ex : (castZ[R] (P.dirX d a b)).map φ = castZ[S] (P.dirX d a b) := by ext; simp
  rw [readX, Matrix.map_mul, es, ex, readX]

/-- Target in shear coordinates. -/
def target (E : P.B.W → ℂ) (d : P.Addr) (a : d.Arg) (b : Bool) : P.L.Shear ℂ :=
  P.readX (P.link E) d a b * P.C⁻¹.val

end Readout

variable (m : ℕ)

def incrX (d : P.Addr) (a : d.Arg) (b : Bool) (j : P.Spine m) :=
  castZ[P.Zn] (P.dirX d a b) * (P.frame j.1).val

def incrY (d : P.Addr) (b : Bool) (j : P.Spine m) :=
  P.L.dy (P.frame j.1) (P.dirY d b)

def mechY (d : P.Addr) (b : Bool) : P.GateMat m qbar :=
  P.L.rawY (P.incrY m d b) (castZ[qbar] (P.dirY d b))

variable (u : P.T → qbar)

def mechX (d : P.Addr) (a : d.Arg) (b : Bool) : P.GateMat m qbar :=
  P.L.rawX P.padQ (P.incrX m d a b) (P.readX u d a b)

def letter {m} (g : P.Instrument m) (d : P.Addr) (a : d.Arg) : Letter → P.GateMat m qbar
  | .X b => P.mechX m u d a b
  | .Y b => P.mechY m d b
  | .H b => P.mech g b

/-- Arithmetic column gate. -/
def raw {m} (g : P.Instrument m) (d : P.Addr) (a : d.Arg) :=
  play (P.letter u g d a)

variable (E : P.B.W → ℂ) (σ : P.Gal)
variable (d : P.Addr) (a : d.Arg) (b : Bool)

lemma exact_X :
    (P.sys E σ).X (P.F m σ) (P.dirX d a b) =
      P.L.rawX (P.padC (P.cyc σ)) (P.incrX m d a b) (P.target E d a b) := by
  rw [System.X]
  simp_rw [dirX, sys_dx]
  rfl

lemma exact_Y :
    (P.sys E σ).Y (P.F m σ) (P.dirY d b) =
      P.L.rawY (P.incrY m d b) (castZ[ℂ] (P.dirY d b)) := by
  have h (j : P.Spine m) : P.L.dy (P.F m σ j) (P.dirY d b) = P.incrY m d b j := by
    rw [F_eq, incrY, dy, dy, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    rw [← map_inv, gale, MonoidHom.comp_apply, MonoidHom.comp_apply, linear_dirY]
  rw [System.Y, System.liftY, sys]
  dsimp only
  rw [C, linear_dirY]
  simp_rw [h]

lemma map_mechY :
    (P.mechY m d b).map (P.emb σ) = (P.sys E σ).Y (P.F m σ) (P.dirY d b) := by
  have h : (castZ[qbar] (P.dirY d b)).map (P.emb σ) = castZ[ℂ] (P.dirY d b) := by ext; simp
  rw [exact_Y, mechY, map_rawY, h]

abbrev taps := P.emb 1 ∘ u

lemma map_mechX (h : P.emb σ ∘ u = P.taps u) :
    (P.mechX m u d a b).map (P.emb σ) =
      P.L.rawX (P.padC (P.cyc σ)) (P.incrX m d a b) (P.readX (P.taps u) d a b) := by
  rw [mechX, map_rawX, map_readX, h]
  rw [funext (P.map_padQ σ)]

lemma play_map {m} (g : P.Instrument m) :
    (P.raw u g d a).map (P.emb σ) =
      play (fun l => (P.letter u g d a l).map (P.emb σ)) := by
  rw [raw, play_eq, play_eq]
  simp only [Matrix.map_mul]

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
