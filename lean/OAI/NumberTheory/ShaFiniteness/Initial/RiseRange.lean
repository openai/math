module
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseHot
public import OAI.NumberTheory.ShaFiniteness.FS.Plate

/-!
# Lag bounds through the station
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth Square HX

set_option synthInstance.maxSize 4096

abbrev lip (s : Stamp) : Slot := std s

@[simp] theorem lip_a (s : Stamp) : (lip s).a = std s.a := by standardize; rfl
@[simp] theorem lip_b (s : Stamp) : (lip s).b = std s.b := by standardize; rfl
@[simp] theorem lip_t (s : Stamp) : (lip s).t = std s.t := by standardize; rfl

variable (u : Play) (s : Stamp) (p : Nat.Primes)

theorem lip_mod : (lip s).Mod u.z.u := by
  rw [Slot.Mod, lip_a, lip_t, show (std s.a)⁻¹ = std s.a⁻¹ by standardize; rfl]
  trop

theorem lip_live : u.z.Live (lip s) := u.z.live (u.lip_mod s)

def fareIdx (d : ℝ) : ℕˢ := ★[e := qExponent u.d.n p d](e.toNat)

theorem fareIdx_val {d : ℝ} (hd : 0 ≤ d) :
    (u.fareIdx p d : ℤˢ) = qExponent u.d.n p d := by
  have h := qExponent_nonneg (n := u.d.n) (Fits.large u.d.S) p hd
  unfold fareIdx
  standardize with h; exact Int.toNat_of_nonneg h

theorem playY_mint {d : ℝ} (hd : 0 ≤ d) (m : Mode) :
    u.playY (lip s) p m m (u.mint p d) = u.z.powY (lip s) (std p) m (u.fareIdx p d) := by
  rw [mint, playY_lift, Setup.send_pow, Plates.powY, u.fareIdx_val p hd]

theorem lip_log : HPrime.log (std p) = std (Real.log p.val) := by standardize; rfl

theorem fareIdx_fare {d : ℝ} (hd : 0 ≤ d) :
    HasSt (u.z.fare (std p) (u.fareIdx p d)) d := by
  rw [u.fareIdx_val p hd, Params.fare, lip_log]
  exact qLog_hasSt (Fits.large u.d.S) p d

variable {m : Mode}

theorem lip_flag (hm : Plain m) :
    HasSt ((lip s).t * HPrime.log (std p) * m.flag) (s.t * Real.log p.val) := by
  rw [lip_t, lip_log, show m.flag = 1 by rcases hm with rfl|rfl <;> standardize <;> simp, mul_one]
  exact (HasSt.of_std _).mul (HasSt.of_std _)

theorem mint_range_low (hm : Plain m) {d : ℝ} (hd : 0 ≤ d) {w : ℝ}
    (hw : w < s.lo p d) :
    (u.playY (lip s) p m m (u.mint p d)).range ≤
    (u.z.Y (lip s) (std p) m).rollIm (u.z.G.res (std w)) := by
  rw [u.playY_mint s p hd]
  apply u.z.powY_range_le (u.lip_live s) (u.has p) (u.valid hm) (by trop)
  rw [lip_b]
  refine .of_le (hasSt_lt ((HasSt.of_std w).mul (HasSt.of_std s.b))
    ((u.fareIdx_fare p hd).sub (lip_flag s p hm)) ?_).le
  rw [←lt_div_iff₀ s.pos', sub_div]
  exact hw.trans_le (sub_le_sub (min_le_right _ _)
    (div_le_div_of_nonneg_left (mul_nonneg s.t_pos.le (prime_log_pos p).le) s.pos s.lt.le))

theorem mint_range_high (hm : Plain m) {d : ℝ} (hd : 0 ≤ d) {w : ℝ}
    (hw : -s.lo p (-d) < w) :
    (u.z.Y (lip s) (std p) m).rollIm (u.z.G.res (std w)) ≤
    (u.playY (lip s) p m m (u.mint p d)).range := by
  rw [u.playY_mint s p hd]
  apply u.z.le_powY_range (u.lip_live s) (u.has p) (u.valid hm) (by trop)
  rw [lip_a]
  refine .of_le (hasSt_lt ((u.fareIdx_fare p hd).add (lip_flag s p hm))
    ((HasSt.of_std w).mul (HasSt.of_std s.a)) ?_).le
  rw [←div_lt_iff₀ s.pos, add_div]
  rw [Stamp.lo, neg_div, neg_sub] at hw
  refine lt_of_le_of_lt ?_ hw
  exact (by rw [sub_neg_eq_add, add_comm]; rfl :
    d/s.a + _ ≤ s.err p - -(d/s.a)).trans (sub_le_sub_left (min_le_left _ _) _)

end OAI.NumberTheory.ShaFiniteness.Init.Play
