/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Girder
public import OAI.NumberTheory.RankCircuits.Assembly.Sport
public import OAI.NumberTheory.RankCircuits.Assembly.Grip

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

open ScaleSeq St SQ Collision Prism
variable {ε : ℝˢ} (d : Recipe) (q : Strip)
local notation "ι" => z.main.G.ofReal
local notation "s" => q.slot ε
local notation "e" => z.main.G.res ε
local notation "V" => z.main.X (q.slot ε)
local notation "body" => z.torque.body (q.slot ε) 0



/-- Also slow enough for marker coarsening. -/
@[trop_unfold]
def Strut (ε) := Pace ε ∧ (QS 1000).Mod ε⁻¹

namespace Strip

omit [PlaceAPI]

lemma strut_slow : ∀ᶠ ε in Slow, Strut ε := by
  filter_upwards [slow_pace,slow_lt (QS 1000) (by trop only)] with ε p h
  trop

/-- Coarse marker δ per ε. -/
def grain := d.η / Real.sqrt q.s

lemma grain_pos : 0 < q.grain d := by cash [q.s_pos,d.jitter] unfold [grain]

lemma grain_waste : q.grain d ≤ q.waste d := by
  cash [d.jitter,d.small,q.blemish_pos,q.vol_pos,q.s_pos] unfold [grain,waste]

lemma grain_kindling (r : Strut ε) : Kindling (ε * std (q.grain d)) := by
  trop only [r, show 0 < std (q.grain d) from std_strictMono (q.grain_pos d)]

lemma grain_phase (p : Pace ε) (rk : d.rank = true) (i) :
    |phase (s).a (marker d q 0 ε i)| ≤ ε * std (q.grain d) := by
  have b := marker_bound d q 0 p.1.le i
  have u : |(beat d 0 : ℝ)| + d.η = d.η := by simp [beat,rk]
  rw [u] at b
  rw [phase, slot_a, abs_div, abs_div, abs_of_pos (by trop only : 0 < shearBase)]

  rw [grain,std_div,show hsqrt (std q.s) = std (Real.sqrt q.s) by standardize; rfl]
  have h : 0 < std (Real.sqrt q.s) := std_strictMono (Real.sqrt_pos.mpr q.s_pos)
  rw [abs_of_pos h,mul_div_assoc']
  apply div_le_div_of_nonneg_right _ h.le
  rw [div_le_iff₀ (by trop only), mul_right_comm ε]
  exact b.trans (mul_le_mul_of_nonneg_right (div_le_self (by trop only [p])
    (std_strictMono.monotone d.casts)) (std_strictMono.monotone d.jitter.le))

end Strip


namespace Cab

variable (F : Cab z)

def brace (ε : ℝˢ) :=
  F.torch.girder (q.slot ε) (ε * std (q.grain d)) (F.word d q 0 ε)

lemma brace_freight (r : Strut ε) (rk : d.rank = true) :
    z.main.Freight s (F.brace d q ε).hom
      (std (coarseK z.E * q.grain d) * ((s).mu * ε)) := by
  have h := q.grain_kindling d r
  apply (F.torch.girder_freight h (by trop only [r.1.site q])
    (θ:=ε * std (q.grain d)) (by trop only [h]) ?_).relax
  · rw [std_mul,sq,← mul_assoc,mul_div_cancel_right₀ _ (by trop only [h])]
    apply AlmostLE.of_le <| le_of_eq _
    ring
  · intro i
    rw [word_eq,icomp_apply]
    exact q.grain_phase d r.1 rk _


section
omit [PlaceAPI]

lemma normalize_limit {G : Scale} {x : G.R} {a : ℝ} {k b : ℝˢ}
    (hk : k ≼ₐ[G.v] 1) (bp : 0 < b) (m : b ≼ₐ[k] 1) (n : 1 ≼ₐ[k] b)
    (h : x.val ≤ₐ[k] std a * b) :
    Capped (x / G.res b) a := by
  change (x / G.res b).val ≤ₐ[2] std a
  rw [Scale.R.val_div]
  have i : x.val ≤ₐ[k] std a * (G.res b).val :=
    h.trans ((AlmostEq.mul_left (by trop only [m,hk]) (by trop only)).le)
  have j := i.mul_right_nonneg (z:=(G.res b).val⁻¹) (by trop only [bp,m,n,hk]) (by trop only [m,n,hk])
  rw [mul_inv_cancel_right₀ (by trop only [bp,m,n,hk]),← div_eq_mul_inv] at j
  trop -triggers only [j]
end

local notation "μ" => z.main.G.res (Slot.mu (q.slot ε))

lemma brace_pole (r : Strut ε) (rk : d.rank = true) :
    Capped (((body).pole (body) (F.brace d q ε).hom +
      (body).pole (body) (F.brace d q ε).symm.hom)/μ/e)
      (2 * coarseK z.E * q.waste d) := by
  have f := F.brace_freight d q r rk
  rw [div_div,← Scale.res_mul (by trop only [r.1.site q]) (by trop only [r.1])]

  apply Capped.mono (a:=2*(coarseK z.E * q.grain d)) _
    (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left (q.grain_waste d)
        (by linarith [coarseK_pos z.E]))
  apply normalize_limit (k:=z.main.u.v) (by trop only) (by trop only [r])
    (by trop only [r,r.1.site q]) (by trop only [r,r.1.site q])
  rw [two_mul,std_add,add_mul]
  exact ((f.sq z.torque z.main.u.mod_zero z.torque.ready_coat).pole).add
    ((f.inverse.sq z.torque z.main.u.mod_zero z.torque.ready_coat).pole)
