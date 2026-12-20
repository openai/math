/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Invoice
public import OAI.NumberTheory.RankCircuits.Assembly.Reserve

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

open ScaleSeq St SQ

variable {ε : ℝˢ} (p : Pace ε) (q : Strip)
local notation "ι" => z.main.G.ofReal
local notation "s" => q.slot ε
local notation "e" => z.main.G.res ε
local notation "μ" => z.main.G.res (Slot.mu (q.slot ε))
local notation "D" => z.main.G.res deskScale.v


namespace Strip

section
omit [PlaceAPI]

/-- Storage literal radius and grab radius. -/
def grip (ε : ℝˢ) := ε * std q.store / 12

include p

lemma grip_bounds : 0 < q.grip ε ∧ q.grip ε ≺ 1 := by
  unfold grip
  trop only [p,show 0 < std q.store from std_strictMono q.store_pos]

lemma grip_pos : 0 < q.grip ε := (q.grip_bounds p).1

lemma grip_mod : deskScale.Mod (q.grip ε) := by trop only [q.grip_bounds p]

lemma grip_ratio :
    z.main.G.res (q.grip ε) / e = ι (q.store/12) := by
  rw [grip, mul_div_assoc,show std q.store/12 = std (q.store/12) by standardize; rfl,
    Scale.res_mul (by trop only [p]) (by trop only),Scale.res_std,
    mul_div_cancel_left₀ _ (by rtrop only [p])]

lemma grip_store : Capped (z.main.G.res (q.grip ε) / e) q.store := by
  rw [q.grip_ratio p]
  exact (Capped.refl _).mono (by linarith [q.store_pos])


variable (d : Recipe)

def waste := q.blemish/q.vol + Real.sqrt d.η / Real.sqrt q.s

omit p in
lemma waste_pos : 0 < q.waste d := by cash [q.blemish_pos,q.vol_pos] unfold [waste]

lemma charge_grip {P x : z.main.G.R} {C : ℝ} (c : 0 ≤ C)
    (b : Capped (P/μ/e) (C*q.waste d))
    (h : x ≤ₐ[D] z.main.G.res (q.grip ε) * P) :
    Capped (x / μ / (e)^2) (C * q.loss d) := by
  have m := denomination (z:=z) p q
  apply (b.scale (b:=q.store/12) (by cash [q.store_pos])).settle
  · change _ ≤ₐ[_] ι (q.store/12) * _
    rw [← q.grip_ratio p]
    have a := h.mul_right_nonneg (z:=(μ)⁻¹ / (e)^2) (by trop -triggers only [m])
      (by trop -triggers only [m])
    rw [show z.main.G.res (q.grip ε) / e * (P/μ/e) =
      z.main.G.res (q.grip ε) * P * ((μ)⁻¹ / (e)^2) by ring,
      show x / μ / (e)^2 = x * ((μ)⁻¹ / (e)^2) by ring]
    rtrop only [a]
  · cash [q.waste_pos d,q.store_pos,show q.store * q.waste d ≤ q.loss d from q.loss_floor d]


end

variable (d : Recipe)
include p
lemma waste_tax :
    Capped ((2 * z.main.G.res (z.torque.tax (s)))/μ/e)
      (2*overhead z * q.waste d) := by
  apply (cash_tax p q (w:=2) (by norm_num) (by rw [cast_ofNat]; exact .refl _)).mono
  cash [(over_bounds z).1] unfold [waste]
