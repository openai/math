module
public import OAI.NumberTheory.ShaFiniteness.Jets.ColumnBound
public import OAI.NumberTheory.ShaFiniteness.Jets.Transfer

/-!
## Sharp local heights of transfers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Jet

variable {E : Geo} {w : World} {d j k : ℕ} [NeZero d] {H : Packet E d j}
  {P : Pt} {M : ℝ}

lemma pow_raise {x y : ℝ} {m n : ℕ} (hx : 0 ≤ x) (hle : x ≤ y) (hy : 1 ≤ y) (hm : m ≤ n) :
    x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ hx hle _).trans (pow_le_pow_right₀ hy hm)

namespace Chart

/-- Chart used to realize `u = mX`. -/
def scaled (E : Geo) (P : Pt) (m : ℕ) [NeZero m] : Chart E P :=
  ⟨(m:ℂ)⁻¹ • param E P, (jump_param E P).smul (by simp [NeZero.ne m])⟩

variable (m : ℕ) [NeZero m]

lemma based_scaled {K : Amb} (hP : P ∈ Defined E K) : (scaled E P m).Based K :=
  ⟨hP, fun s hs => by simp only [scaled, galois_smul, map_inv₀, map_natCast, based_param hP s hs]⟩

@[simp] lemma scaled_atPoint (Q) : (scaled E P m).atPoint Q = scaled E Q m := by
  ext; simp [scaled]

lemma scaled_price {D : Disk E w} (h : D.Tiny) :
    D.Price (scaled E D.center m) (E.slack w ^ 13 / D.r * w.v m) := by
  apply h.price.change
  have eq : (std E D.center).t / (scaled E D.center m).t = constant (m:ℂ) := by
    rw [div_eq_iff (scaled E D.center m).jump.ne]
    simp only [std_t, scaled, smul_def, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (NeZero.ne (m:ℂ)), map_one, one_mul]
  rw [eq]
  exact Disk.holds_constant le_rfl

end Chart

namespace Packet.Budget

lemma shift_column (h : H.Budget w P M) (t : Grid d) (i : Coord d j) :
    h.disk.Holds (shift t.val (H.column i)) ((M ^ j) ^ 600) := by
  apply ((h.grid t).column i).shift
  simp [Disk.mem_iff]

lemma function (h : H.Budget w P M) (x y : Coord d j) :
    h.disk.half.Holds (H.function x y) ((M ^ 650) ^ j) := by
  apply ((h.shift_column x.1 y).moving h.tiny x.2).mono
  rw [r, pow_right_comm M, show (650:ℕ) = 600 + 50 from rfl, pow_add, mul_pow]
  have m := one_pos.trans_le h.one
  exact mul_le_mul_of_nonneg_left (pow_raise (by mist only [m])
    (by mist only [h.slack]) (by mist only [h.one]) x.2.isLt.le) (by positivity)

lemma bound (h : H.Budget w P M) (x y : Coord d j) :
    w.v (H.center P x y) ≤ (M ^ 650) ^ j := by
  rw [← H.function_eval h.clear]
  exact (h.function x y).center

lemma scaled (h : H.Budget w P M) (m : ℕ) [NeZero m] (x y : Coord d j) (i : Fin k) :
    w.v (cf i (H.transfer ((Chart.scaled E P m).jet k) x y)) ≤
      (M ^ 650) ^ j * (M ^ 46 * w.v m) ^ i.val := by
  rw [H.transfer_eq h.clear]
  have hp := (Chart.scaled_price m h.tiny.half).mono
    (show _ ≤ M ^ 46 * w.v m by rw [Disk.half_r, r]; mist only [h.slack])
  exact (h.function x y).cauchy hp i

end Packet.Budget

end OAI.NumberTheory.ShaFiniteness.Jets
