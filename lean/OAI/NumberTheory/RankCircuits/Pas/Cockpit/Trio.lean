/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Board.Tune
public import OAI.NumberTheory.RankCircuits.Freeze.Safe

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth
open Igneous.Freeze

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj}
set_option synthInstance.maxSize 4096

section

variable {S : Obj.{0}} [HIdx S]
variable (b : Board S X) (g m y : Dial S X)

structure Trio : Prop where
  gun : b.Tuned g
  mast : b.Tuned m
  yaw : b.Tuned y
  gun_mast : g.Amity m
  gun_yaw : g.Amity y
  mast_yaw : m.Amity y
  gun_eq {k} : LoadsRaw k → g k = y k * m k
  gun_zero : g 0 = 1
  mast_zero : m 0 = 1
  yaw_zero : y 0 = 1
  yaw_add (k l) : y (k+l) = y k * y l

namespace Trio

variable {b g m y} (h : Trio b g m y)
variable {k l : S ⟶ᵢ fixed ℤ}
include h

lemma yaw_neg (x) : y (-x) = (y x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one,← h.yaw_add,neg_add_cancel,h.yaw_zero]

lemma yaw_sub (x z) : y (x-z) = y x / y z := by
  rw [sub_eq_add_neg,h.yaw_add,h.yaw_neg,div_eq_mul_inv]

lemma gun_eq' (hk : LoadsRaw k) : g k = m k * y k := by
  rw [h.gun_eq hk,(h.mast_yaw hk hk).eq]

lemma gun_mul (hk : LoadsRaw k) (hl : LoadsRaw l) :
    g k * g l = y (k+l) * (m k * m l) := by
  rw [h.gun_eq hk,h.gun_eq hl,mul_assoc,(h.mast_yaw hk hl).left_comm,h.yaw_add,mul_assoc]

lemma move_zero {n} (x : HP S (HFin n)) : b.move g x 0 = 1 := by
  rw [Board.move_eq,smul_zero,h.gun_zero,one_mul,h.gun.toFueled.wheel_zero]

end Trio
end

variable {z : Archive} {k : Steps z}

lemma LoadsRaw.tunable (h : LoadsRaw k) : Tunable k :=
  fun i => by trop [h i]

lemma LoadsRaw.safe_rock (h : LoadsRaw k) (T : Torch z) : Safe (T.rock k) :=
  T.rock_safe h.tunable

lemma LoadsRaw.safe_flag (h : LoadsRaw k) (T : Torch z) : Safe (uniform (T.flag k)) :=
  T.flag_safe h.tunable


def Harmonic (P : zMat z.Spect) (u v : Swarm z) : Prop :=
  ∀ i j, P i j ≠ 0 → ∀ σ, u σ j = v σ i

variable {P : zMat z.Spect} {l : Steps z} (T : Torch z)

lemma Fits.harmonic_rock (h : Fits P k l) : Harmonic P (T.rock k) (T.rock l) := by
  intro i j hij σ
  rw [T.rock_apply,T.rock_apply,h i j hij]

lemma Fits.harmonic_flag (h : Fits P k l) : Harmonic P (uniform (T.flag k)) (uniform (T.flag l)) := by
  intro i j hij σ
  rw [uniform_apply,uniform_apply,T.flag_apply,T.flag_apply,h i j hij]

lemma Fits.harmonic_pivot (h : Fits P k l) : Harmonic P (T.pivot k) (T.pivot l) := by
  intro i j hij σ
  rw [T.pivot_apply,T.pivot_apply,h i j hij]

structure Rigged (b : Board z.Spect X) (f : Swarm z → X.Aut) : Prop where
  fuel : b.Fueled
  one : f 1 = 1
  mul {u v} : Safe u → Safe v → Safe (u*v) → f (u*v) = f u * f v
  commute {u v} : Safe u → Safe v → Commute (f u) (f v)
  fits {P u v} : LoadsMat P → Safe u → Safe v → Harmonic P u v →
    SemiconjBy (b.seat P) (f u).hom (f v).hom

lemma Rigged.trio {b : Board z.Spect X} {f} (h : Rigged b f)
    (g m y : Dial z.Spect X) (hg : ∀ x, g x = f (T.rock x))
    (hm : ∀ x, m x = f (uniform (T.flag x)))
    (hy : ∀ x, y x = f (T.pivot x)) :
    Trio b g m y where
  gun := ⟨h.fuel,
    fun k l hk hl => by rw [hg,hg]; exact h.commute (hk.safe_rock T) (hl.safe_rock T),
    fun hp hk hl r => by rw [hg,hg]; exact h.fits hp (hk.safe_rock T) (hl.safe_rock T) (r.harmonic_rock T)⟩
  mast := ⟨h.fuel,
    fun k l hk hl => by rw [hm,hm]; exact h.commute (hk.safe_flag T) (hl.safe_flag T),
    fun hp hk hl r => by rw [hm,hm]; exact h.fits hp (hk.safe_flag T) (hl.safe_flag T) (r.harmonic_flag T)⟩
  yaw := ⟨h.fuel,
    fun k l _ _ => by rw [hy,hy]; exact h.commute (T.pivot_safe _) (T.pivot_safe _),
    fun hp _ _ r => by rw [hy,hy]; exact h.fits hp (T.pivot_safe _) (T.pivot_safe _) (r.harmonic_pivot T)⟩
  gun_mast _ _ hk hl := by rw [hg,hm]; exact h.commute (hk.safe_rock T) (hl.safe_flag T)
  gun_yaw _ _ hk _ := by rw [hg,hy]; exact h.commute (hk.safe_rock T) (T.pivot_safe _)
  mast_yaw _ _ hk _ := by rw [hm,hy]; exact h.commute (hk.safe_flag T) (T.pivot_safe _)
  gun_eq hk := by rw [hg,hy,hm]; exact h.mul (T.pivot_safe _) (hk.safe_flag T) (hk.safe_rock T)
  gun_zero := by rw [hg,T.rock_zero,h.one]
  mast_zero := by rw [hm,T.flag_zero, show uniform (1 : Vibe z) = 1 by standardize; rfl]; exact h.one
  yaw_zero := by rw [hy,T.pivot_zero,h.one]
  yaw_add k l := by
    rw [hy,T.pivot_add,hy,hy]
    exact h.mul (T.pivot_safe _) (T.pivot_safe _) (T.pivot_add k l ▸ T.pivot_safe _)

end OAI.NumberTheory.RankCircuits.Pas
