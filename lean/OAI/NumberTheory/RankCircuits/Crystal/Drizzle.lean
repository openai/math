module
public import OAI.NumberTheory.RankCircuits.Crystal.Parcel
public import OAI.NumberTheory.RankCircuits.Crystal.Breeze
import OAI.NumberTheory.RankCircuits.Place.Complete

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Port
open NSA

open Growth ScaleSeq Square Igneous Harp

variable {E : EC.Env} {p : HPrime}

open Deck

/-- Error budget for affine (not slope) part of local degree. -/
@[trop_unfold] abbrev allowance := expJ 5

/-- Magnitude ceiling: comfortably fits all of S. -/
@[trop_unfold] abbrev brim := expJ 4

def flask : ℕˢ := hnceil brim

@[scoped trop_trigger hnatCast] lemma flask_low :
    brim ≤ (flask : ℝˢ) ∧ (flask : ℝˢ) ≤ 2 * brim := by
  unfold flask; xrtrop +cash

set_option exponentiation.threshold 10000 in
lemma span (E : EC.Env) : ★[J := job E, b := brim, f := flask](
    ∀ r : Rain J, r.q.val ≤ b → r.Span f) := by
  have le := flask_low.1
  have big : 100 ≤ flask := by xrtrop +cash
  have small : flask^10000 < masterN E ^ 2 := by xrtrop +cash
  standardize with le big small
  intro r h
  exact ⟨by exact_mod_cast big, by exact_mod_cast h.trans le,small⟩

lemma depth_le : 16*sealDepth ≤ flask := by xrtrop +cash
lemma depth_le' : 16*sealDepth ≤ flask^2 := by xrtrop +cash

variable (i : Iris E) (α β : Ore (gust E i.p)) (w : GridM E)

@[internal] def plaid : GridM E ×ᵢ GridM E ⟶ᵢ GridM E :=
  opack (fun xy => grow i α (ifst xy) + grow i β (isnd xy) + w)

lemma plaid_apply (x y) :
    plaid i α β w (ipair x y) = grow i α x + grow i β y + w := by standardize; rfl

theorem tilt (q : i.p.num ≤ brim) (ha : bulk α ≤ brim) (hb : bulk β ≤ brim)
    {j : ℕˢ} (hj : j ≤ brim) :
    Crafted i j allowance allowance
      (opack fun xy => dew E (plaid i α β w xy) ^ j) := by
  have := placeAPI
  have ha : bulk α ≤ flask := by xrtrop +cash only [ha]
  have hb : bulk β ≤ flask := by xrtrop +cash only [hb]
  have hj : j + 16*sealDepth ≤ flask ^ 2 := by xrtrop +cash only [hj]
  have low : flask^110 ≤ hnceil allowance := by xrtrop +cash
  have sp := span E
  standardize with q ha hb hj low sp
  intro r he
  subst i
  have h := (Forecast.freeze r).tilt (sp r q) ha hb w j hj
  exact ⟨h.1, h.2.inflate ⟨low,low⟩⟩

private lemma slope_floor {x c b : ℕˢ} {v : ℝˢ} (h : b ≤ brim)
    (hv : ((x : ℝˢ)^2 + (c : ℝˢ)^2)*2*b + allowance ≤ v) :
    ((x^2+c^2)*2+2)*b + flask^100 ≤ hnceil v := by
  xrtrop +cash

private lemma slope_roof {x c : ℕˢ}
    (h : (x : ℝˢ)^2 ≤ roof E) (g : (c : ℝˢ)^2 ≤ roof E) :
    (x^2+c^2)*2+2 < masterN E ^ 2 := by xrtrop +cash

theorem probe (q : i.p.num ≤ brim) (ha : bulk α ≤ brim) (hb : bulk β ≤ brim)
    (s : Hy Bool) {c l k : ℕˢ} {d e : ℝˢ} (bal : l*k = c*c)
    (h₁ : (l : ℝˢ)^2 ≤ roof E) (h₂ : (k : ℝˢ)^2 ≤ roof E) (h₃ : (c : ℝˢ)^2 ≤ roof E)
    (hd : ((l : ℝˢ)^2 + (c : ℝˢ)^2)*2*(bulk α) + allowance ≤ d)
    (he : ((k : ℝˢ)^2 + (c : ℝˢ)^2)*2*(bulk β) + allowance ≤ e) :
    Crafted i 0 d e (opack fun xy =>
      pickRead (basicPick E s) (c • plaid i α β w xy)) := by
  have := placeAPI
  have lo := slope_floor ha hd
  have hi := slope_floor hb he
  have ha : bulk α ≤ flask := by xrtrop +cash only [ha]
  have hb : bulk β ≤ flask := by xrtrop +cash only [hb]
  have sp := span E
  have de := depth_le'
  have xr := slope_roof h₁ h₃
  have yr := slope_roof h₂ h₃
  standardize with q ha hb bal lo hi xr yr sp de
  rintro r rfl
  have h := (Forecast.freeze r).probe (sp r q) de ha hb s (c • w) c l k bal xr yr
  simp only [← smul_add] at h
  exact ⟨h.1,h.2.inflate ⟨lo,hi⟩⟩

end OAI.NumberTheory.RankCircuits.Crystal.Port
