module

public import OAI.NumberTheory.RankCircuits.Freeze.Badge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Arena
open scoped Surf

variable {E : Env}
variable {g : Scale} {A : Arena g} {V : A.Obj}

variable {z : Archive}

@[trop_unfold] abbrev chill := (Q 1800)⁻¹
@[trop_unfold] abbrev drip := (Q 1700)⁻¹

namespace Reef

open Torch

variable (R : Reef z.E V) (T : Torch z) (X : V.Pt)

/-- Normalized upper budget, with chill floor on tiny resolutions.
Heat of the standard torch resolution is under this floor. -/
def Banked : Prop :=
  QS 3000 ≤ g ∧ ∃ K : ℝˢ, 0 ≤ K ∧ K ≼ 1 ∧
    ∀ r, r ∣ masterN z.E → T.heat r ≤ 1 →
    R.Paid X r (g.res (chill + K * T.heat r))

variable {R T X}

namespace Banked

theorem standard (h : R.Banked T X) :
    ∃ r : g.R, r.val ≼ chill ∧ R.Paid X T.c r := by
  obtain ⟨hg,K,n,k,h⟩ := h
  specialize h T.c T.c_dvd (by rw [T.heat_c]; trop)
  rw [T.heat_c] at h
  exact ⟨_,by rtrop,h⟩

private theorem ball_cast (E : Env) :
    (ballast E:ℝˢ) = std (ballast E:ℝ) := by standardize; rfl

theorem jitter (h : R.Banked T X)
    {y w} (hy : Batten T.c y) (hw : Batten T.c w) (hp : Batten T.c (y+w)) :
    (R.spray X (mark T.c y * mark T.c w) (mark T.c (y+w))).val ≺ drip := by
  obtain ⟨r,t,p⟩ := h.standard
  rtrop [ball_cast z.E,p.jitter hy hw hp,R.spray_nonneg X (mark T.c y * mark T.c w) (mark T.c (y+w)),h.1]

theorem badge_add (h : R.Banked T X) {i j} (hi : Jet i) (hj : Jet j) (hp : Jet (i+j)) :
    (R.spray X (T.badge i * T.badge j) (T.badge (i+j))).val ≺ drip := by
  have p := T.high.batten hp
  unfold badge badgeAt
  rw [show (i+j) • T.y = i • T.y + j • T.y by standardize; exact add_smul ..] at p ⊢
  exact h.jitter (T.high.batten hi) (T.high.batten hj) p

theorem climb_small (h : R.Banked T X) {a b}
    (ab : a ∣ b) (hb : b ∣ masterN z.E) (heat : T.heat b ≤ 1)
    (y) (hy : ∀ r, a ∣ r → r ∣ b → Batten r y) :
    (R.spray X (mark a y) (mark b y)).val ≼
      ((depthN z.E : ℝˢ) * chill + T.heat b) := by
  obtain ⟨hg,K,n,k,p⟩ := h
  have e (r) : levelCharge (K * T.baseHeat) r = K * T.heat r := by
    unfold levelCharge Torch.heat; rw [mul_assoc]
  have pos : 0 ≤ T.baseHeat := by trop [T.heat_eq]
  have tn : 0 ≤ T.heat b := by rw [T.heat_unfold]; positivity
  have pr (r) (_ : a ∣ r) (rb : r ∣ b) :
      R.Paid X r (g.res (chill + levelCharge (K * T.baseHeat) r)) := by
    rw [e]
    refine p r (by standardize with rb hb; exact dvd_trans rb hb) (le_trans ?_ heat)
    rw [T.heat_unfold,T.heat_unfold]
    have nn : 0 ≤ (r:ℝˢ) := by standardize; positivity
    gcongr
    exact rung_le rb hb
  have s := R.climb X (by trop) ab hb (by positivity) (by trop)
    (by rw [e]; trop) (by trop) pr y hy
  rw [e] at s
  rtrop [R.spray_nonneg X (mark a y) (mark b y),ball_cast z.E]

theorem badge_coarse (h : R.Banked T X) {j} (s : Jet j) {b} (hb : T.High b)
    (heat : T.heat b ≤ 1) :
    (R.spray X (T.badge j) (T.badgeAt b j)).val ≼ drip + T.heat b := by
  have p := h.climb_small hb.1 hb.2 heat (j • T.y) (fun r ar rb => by
    have b1 := hb.2
    have e : T.High r := ⟨ar,by standardize with rb b1; exact dvd_trans rb b1⟩
    exact e.batten s)
  have nn : 0 ≤ T.heat b := by trop [T.heat_unfold b,T.heat_eq]
  unfold badge badgeAt; trop

end Banked
end Reef
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
