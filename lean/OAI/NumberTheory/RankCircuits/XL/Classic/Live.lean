module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Echo

/-! `echo` after all scalings. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

open North

variable (p : Primes) {q : Primes} {f : Music}

def rightEar : Ear p := (exists_ear p 1).choose

theorem rightEar_ne : listen (rightEar p) 1 ≠ 0 := by
  change rightEar p (beam p 1) ≠ 0
  rw [map_one, rightEar, (exists_ear p 1).choose_spec.1]
  exact Divs.coin_one_ne_zero p

def live : Music →+ (QL p →ₗ[ℤ_[p]] Symb (Divs p)) where
  toFun f := {
    toFun a := echo (rightEar p) ((beam p).symm a • f)
    map_add' a b := by rw [map_add, add_smul, map_add]
    map_smul' r a := by
      rw [Algebra.smul_def, map_mul, mul_smul, unbeam_int, echo_tuning]; rfl }
  map_zero' := LinearMap.ext fun a => by simp
  map_add' f g := LinearMap.ext fun a => by simp [smul_add]

theorem live_apply (f : Music) (a : QL p) :
    live p f a = echo (rightEar p) ((beam p).symm a • f) := rfl

namespace Cusp

theorem live_detect (hf : Cusp f) (h : live p f = 0) : f = 0 := by
  apply hf.periods_detect
  ext k x y
  change periods f k x y = 0
  by_contra ne
  apply rightEar_ne p
  have e := congrArg (fun s : Symb (Divs p) => s k x y)
    (LinearMap.congr_fun h (beam p (periods f k x y)⁻¹))
  simpa [live_apply, echo, ne] using e

variable {p}

theorem live_move (hf : Cusp f) (g : GA) (a : QL p) :
    live p (g • f) a = g • live p f a := by
  rw [live_apply, live_apply, ← smul_comm g, (hf.smul _).echo_move]

theorem live_hec (hf : Cusp f) (q : Primes) (a : QL p) :
    live p (Hec q f) a = Hec q (live p f a) := by
  rw [live_apply, live_apply, ← Hec_smul, (hf.smul _).echo_hec]

theorem live_center (hf : Cusp f) (h : Centered f) (a : QL p) : Centered (live p f a) :=
  (hf.smul _).echo_center _ (h.smul _)

theorem live_fixed (hf : Cusp f) {L : Level} (h : Fixed L f) (a : QL p) :
    Fixed L (live p f a) :=
  (hf.smul _).echo_fixed _ (h.smul _)

theorem live_new (hf : Cusp f) {n : ℕ} (h : New q n f) (a : QL p) : New q n (live p f a) :=
  (hf.smul _).echo_new _ (h.smul _)

end Cusp

theorem live_int (n : ℤ) (f : Music) (a : QL p) :
    live p ((n : ℂ) • f) a = n • live p f a := by
  rw [Int.cast_smul_eq_zsmul, map_zsmul, LinearMap.smul_apply]

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
