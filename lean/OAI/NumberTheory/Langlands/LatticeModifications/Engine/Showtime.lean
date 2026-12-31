module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Production
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Repulsion energy and engine conclusion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine

open Rates Real Finset

variable {g : Bounds} {m : Micro} {w : Stock m} {Leg α J C : Type}
  {c : ClockData Leg} {tag : w.Leaf → α} {o : Orders c α J C}
variable [Fintype Leg] [Fintype J] [Fintype C] [DecidableEq C]
variable {u : ℝ} {h : Chassis c} {a : Roster g tag o}
open MeterTree

namespace Production
variable (p : Production a h u)

set_option backward.isDefEq.respectTransparency.types false in
def tip (i : C) : a.r.R.Temp := cap g.s^2 •
  (fun j => if a.r.g.group j = some i then (p.plan.coat i).t j else 0)

def T (i : C) := (p.v (o.focus i)).T

lemma T_range (i) : u/g.B ≤ p.T i ∧ p.T i ≤ u*g.B :=
  ⟨(p.hv _).pos, (p.hv _).top⟩

lemma bright {i b} (hc : (a.e b).color = some i) :
    (p.S b).z.lit = true ∧ (p.S b).v.T = p.T i := by
  refine ⟨(a.e b).on hc, ?_⟩
  rw [T, ← (a.e b).focus i hc]

private lemma coat_bound {i} {j : a.r.R.Slot} (hj : a.r.g.group j = some i) :
    (p.plan.coat i).t j ≤ g.W^4 * p.T i := by
  rcases j with ⟨b, j⟩
  obtain ⟨hc, _⟩ := ((a.e b).group_eq_some j i).mp hj
  obtain ⟨l, e⟩ := p.bright hc
  erw [coat, ite_eq_left hc, ← e]
  exact (p.S b).tint_small l j

def sqCost (i : C) :=
  ∑ j : a.r.R.Slot, a.r.R.wt m j.1 * ((p.tip i j)^2 * g.s ^ (1.5:ℝ))

set_option backward.isDefEq.respectTransparency.types false in
lemma sq_bound (i : C) :
    p.sqCost i ≤ ((2*g.b+1:ℝ)*a.mass i) *
      ((cap g.s^2 * (g.W^4 * p.T i))^2 * g.s ^ (1.5:ℝ)) := by
  have e : a.r.mass i =
      ∑ j : a.r.R.Slot, if a.r.g.group j = some i then a.r.R.wt m j.1 else 0 := by
    rw [← sum_filter, Rig.mass, Reel.Groups.mass]
    exact (sum_subtype _ (by simp; intro; rfl) (fun j : a.r.R.Slot => a.r.R.wt m j.1)).symm
  rw [← a.group_mass, e, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [tip, Pi.smul_apply, smul_eq_mul]
  split
  · rename_i hj
    have : 0 ≤ (p.plan.coat i).t j := (p.fit.coat i j).1
    gcongr
    exact p.coat_bound hj
  · simp

namespace Site

variable {p} {X : Library α h g.p} {x : a.r.R.Paint h g.p}
variable (cvs : p.Site X x)
include cvs

variable [GeoAPI]

private lemma packet_tip (i : C) (b : a.Packet)
    (ht : ∃ r, (p.v (o.focus i)).Tip g.D g.K g.s ((o.job (o.focus i)).view X) r) :
    cap g.s^2 * (p.S b).reading (p.printcoat i b) +
      (if (a.e b).color = some i then cap g.s^2 * p.T i / (3*g.K) else 0) ≤
      Sheet.bill (p := g.p) (ι := a.r.R.Ax h b) (x.packet b) (p.S b).early (fun j => p.tip i ⟨b, j⟩) := by
  rw [printcoat]
  split
  · rename_i hc
    rw [← (a.e b).focus i hc] at ht
    obtain ⟨r, hr⟩ := ht
    obtain ⟨l, e⟩ := p.bright hc
    have mask : (fun j => p.tip i ⟨b, j⟩) =
        (cap g.s^2) • (fun j => if (p.S b).z.mark j then temp (p.S b).tint j else 0) := by
      funext j
      simp only [tip, Pi.smul_apply, p.coat, ite_eq_left hc]
      have iff' : (a.r.g.group ⟨b, j⟩ = some i) ↔ (p.S b).z.mark j = true :=
        ((a.e b).group_eq_some j i).trans (and_iff_right hc)
      simp only [iff']
    rw [mask, ←e]
    exact (cvs.packet b).tip_fee l (r := r) hr
  · rename_i hc
    have mask : (fun j => p.tip i ⟨b, j⟩) = 0 := by
      funext j
      simp [tip, p.coat, hc]
    rw [mask, GeoAPI.blank, (p.S b).reading_zero]
    simp

lemma tip_bill (i : C)
    (ht : ∃ r, (p.v (o.focus i)).Tip g.D g.K g.s ((o.job (o.focus i)).view X) r) :
    cap g.s^2 * (p.plan.coat i).ell + a.mass i * (cap g.s^2 * p.T i / (3*g.K)) ≤
    x.bill m p.plan.early (p.tip i) := by
  have e : (p.plan.coat i).ell =
      ∑ b, a.r.R.wt m b * (p.S b).reading (p.printcoat i b) := rfl
  rw [e, mul_sum, Roster.mass, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have h := mul_le_mul_of_nonneg_left (cvs.packet_tip i b ht) (a.r.R.wt_pos m b).le
  rw [mul_left_comm]
  rw [mul_add, mul_ite, mul_zero] at h
  rw [ite_mul, zero_mul]
  exact h

omit cvs [GeoAPI] in
private lemma numeric (g : Bounds) (hu : 0 < u) (t mass : ℝ) (ht : u/g.B ≤ t)
    (hm : (g.B^3)⁻¹ ≤ mass) :
    let A := cap g.s
    let D := A^2*t*g.s^(1.65:ℝ)
    let M := (2*g.b+1:ℝ) * mass
    A^2 * (u/A) + u/A + 2*(A*u) + D*(M*g.s^(-1.8:ℝ) + A⁻¹) +
      (M*((A^2 * (g.W^4*t))^2 * g.s^(1.5:ℝ))) / (2*D) ≤
      mass * (A^2 * t / (3*g.K)) := by
  dsimp only
  growth [g.coins, g.mid, g.slack, hu, ht, hm]

lemma stops (i : C)
    (ht : ∃ r, (p.v (o.focus i)).Tip g.D g.K g.s ((o.job (o.focus i)).view X) r)
    (H z : ℝ) (hH : H ≤ cap g.s * u) (hz : z ≤ a.r.mass i * g.s ^ (-1.8:ℝ)) :
    Stops m g.s u H p.plan p.swatch (a.r.film tag X) i z := by
  rw [a.group_mass] at hz
  obtain ⟨tl, tu⟩ := p.T_range i
  have tp : 0 < p.T i := (div_pos p.hu g.B_pos).trans_le tl
  let A := cap g.s
  let D := A^2 * p.T i * g.s^(1.65:ℝ)
  have dp : 0 < D := by unfold D A; positivity
  refine ⟨x, cvs.presents.valid, cvs.presents.early, A^2, D,
    by unfold A; positivity, ?_, dp, ?_, ?_⟩
  · unfold A
    growth [g.slack]
  · unfold D A
    growth [g.slack, g.mid, tp, tu, p.hu]
  intro z' sq
  have ez : z' = p.tip i := rfl
  have es : sq = p.sqCost i := rfl
  rw [es, ez]
  apply le_trans _ (cvs.tip_bill i ht)
  rw [mul_add, add_assoc _ _ (u/_), add_assoc _ _ (2*H), add_assoc _ _ (D*_),
    add_assoc _ _ (p.sqCost i / _)]
  apply add_le_add le_rfl
  apply le_trans _ (numeric g p.hu _ _ tl (a.lower_mass i))
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hH (by norm_num)))
    (mul_le_mul_of_nonneg_left (add_le_add hz le_rfl) dp.le))
    (div_le_div_of_nonneg_right (p.sq_bound i) (by positivity))

end Site
end Production

theorem with_geo [GeoAPI] : API := by
  refine api_of_roster ?_
  intro g m w Leg α J C _ _ _ _ c h tag o a u hu v hv
  let p : Production a h u := ⟨v, hu, hv⟩
  change ∃ P F, a.r.Delivers _ _ _ _ _ _ _ _ p.v P F
  refine ⟨p.plan, p.swatch, p.fit, ?_, ?_, ?_⟩
  · intro _ hx
    obtain ⟨_, hs⟩ := p.site hx
    exact hs.reasonable
  · intro _ hx _ _ _ test
    obtain ⟨_, hs⟩ := p.site hx
    exact hs.allows test
  intro _ hx i r tip
  obtain ⟨_, hs⟩ := p.site hx
  exact hs.stops i ⟨r, tip⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Engine
