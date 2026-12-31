module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Metrics
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Texture

/-!
# The dyadic rescaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

open Easel

private def mult (h : Dials) := ⌈(1 + hike h) * h.M / denom h.n⌉₊

lemma denom_pos (n) : 0 < denom n := by
  have := Nat.factorial_pos n
  unfold denom
  positivity

lemma float_pos (n) : 0 < float n :=
  mul_pos (by positivity) (add_pos (mesh_pos n) (thin_pos n))

lemma hike_pos (h) : 0 < hike h :=
  add_pos (float_pos _) h.beta_pos

section

variable (h : Dials)

lemma amp_lo : 1 + hike h ≤ amp h := by
  rw [amp,Dials.z,← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr h.M_pos),
    ← div_le_iff₀ (Nat.cast_pos.mpr (denom_pos _))]
  exact Nat.le_ceil _

lemma amp_pos : 0 < amp h := (add_pos one_pos (hike_pos h)).trans_le (amp_lo _)

lemma amp_hi : amp h ≤ 1 + hike h + denom h.n * h.z := by
  have p := Nat.cast_pos (α:=ℚ) |>.mpr h.M_pos
  have q := Nat.cast_pos (α:=ℚ) |>.mpr (denom_pos h.n)
  rw [amp,Dials.z,← div_eq_mul_inv,div_le_iff₀ p,add_mul (1+hike h),
    mul_assoc _ _ (h.M:ℚ),
    inv_mul_cancel₀ p.ne',mul_one,← le_div_iff₀ q,add_div,div_self q.ne']
  exact (Nat.ceil_lt_add_one (div_pos (mul_pos (add_pos one_pos (hike_pos h)) p) q).le).le

private def Coins (x : ℚ) : Prop := ∃ k : ℕ, amp h * x = k * h.z

private lemma coins_of {x : ℚ} (k : ℕ) (e : (denom h.n : ℚ) * x = k) :
    Coins h x := by
  refine ⟨mult h * k, ?_⟩
  rw [amp,Nat.cast_mul,← e,mult]
  ring

private lemma coins_mesh : Coins h (mesh h.n) := by
  apply coins_of _ ((h.n+1)*((Lane.history (h.n+1) h.n).card+1))
  have := Nat.factorial_pos h.n
  rw [mesh,denom,Nat.cast_mul,mul_right_comm,mul_inv_cancel₀ (by positivity),one_mul]

private lemma coins_thin : Coins h (thin h.n) := by
  apply coins_of _ h.n.factorial
  rw [thin,denom]
  push_cast
  rw [mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

end

lemma dyadic {d : Draft} {t : Token} (e : t.addr.n = d.n) :
    ∃ k : ℕ, scale d * t.pay.q = k * ((dials d).z : ℝ) := by
  have p : Coins (dials d) t.pay.q := by
    rw [Token.pay_q,Token.fee₀]
    split <;> rw [e]
    · exact coins_mesh _
    · exact coins_thin _
  obtain ⟨k,w⟩ := p
  exact ⟨k,by rw [scale]; exact_mod_cast w⟩

lemma one_scale (d) : 1 < scale d := by
  rw [scale,← Rat.cast_one (α:=ℝ),Rat.cast_lt]
  exact (lt_add_of_pos_right _ (hike_pos _)).trans_le (amp_lo _)

lemma scale_pos (d) : 0 < scale d := one_pos.trans (one_scale d)

abbrev coin (d : Draft) : ℝ := (dials d).z

lemma coin_pos (d) : 0 < coin d := Rat.cast_pos.mpr (dials d).z_pos

lemma coin_total (d) : (dials d).M * coin d = 1 := by
  have := (dials d).M_pos
  simp [coin,Dials.z,this.ne']

lemma premium_coin (d : Draft) : ∃ k : ℕ, scale d - 1 = k * coin d := by
  obtain ⟨n,e⟩ := coins_of (dials d) (x := 1) _ (mul_one _)
  have a : scale d = n * coin d := by
    rw [mul_one] at e
    simp [scale,e,coin]
  have h : (dials d).M ≤ n := by
    rw [← Nat.cast_le (α:=ℝ),← mul_le_mul_iff_left₀ (coin_pos d),coin_total,← a]
    exact (one_scale _).le
  exact ⟨_, by rw [Nat.cast_sub h,sub_mul,a,coin_total]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
