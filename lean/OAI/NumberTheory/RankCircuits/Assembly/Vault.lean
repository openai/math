/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Hoard

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

open ScaleSeq Param SQ Filter St

namespace Cab

local notation "g" => z.main.G
local notation "cap" => 20 * deskScale.v
local notation "ι" => z.main.G.ofReal

variable {ε : ℝˢ}


variable (F : Cab z)

lemma cap_y {w} (hw : Wide w) (v) : Capped (sectionCost z w (F.land w (y v))) z.rankR := by
  have t := (F.ticket_ret (y v)).label hw
  have c : ((y v).panel (Dot z.E)).charge = z.rankR := by
    change (Panel.diag 0 v (fun _ => 0)).charge = _
    rw [Panel.charge_const]
    simp [Archive.rankR,Dot]
  rw [c] at t
  exact t

lemma rich (v) :
    ∀ᶠ ε in Slow, ∀ w, VF.Regular w →
      sectionCost z w (F.land w (y v)) ≤ₐ[(z.main.G.res ε)⁻¹] ι z.rankR := by
  let cut : ℝˢ → ℝˢ := fun w => min (Q 1000001) (max (Q 1000001)⁻¹ w)
  have l : Legal cut := by unfold cut; legal
  have b (w) : Wide (cut w) := by unfold cut; trop only
  have h (c : ℝˢ → (g).R) (lc : Legal c) :
      Legal (fun w => - (z.main.sec (cut w)).dg (F.land (cut w) (y v)) * c w - ι z.rankR) := by
    unfold land; legal
  have k : Legal (fun w => sectionCost z (cut w) (F.land (cut w) (y v)) - ι z.rankR) :=
    by
      have k' : Legal (fun w => (z.main.G.res (cut w))⁻¹) := by
        have e (w) : (z.main.G.res (cut w))⁻¹ = z.main.G.res (cut w)⁻¹ :=
          (Scale.res_inv (by trop only [b w]) (by trop only [b w])).symm
        simp_rw [e]
        exact Scale.legal_res_of_mod (by legal) (fun w => by trop only [b w])
      simp only [sectionCost,div_eq_mul_inv]
      exact h _ k'
  have u := uniform_slack_all (G:=g)
    (r:=fun w => sectionCost z (cut w) (F.land (cut w) (y v)) - ι z.rankR)
    (by trop only) k (fun w => by
    have t : sectionCost z (cut w) (F.land (cut w) (y v)) ≤ₐ[2] ι z.rankR :=
      by have i := F.cap_y (b w) v; exact i
    trop only [t])
  filter_upwards [u,slow_pace] with ε t p w hw
  have e : cut w = w := by
    unfold cut
    rw [max_eq_right (by trop only [hw]),min_eq_right (by trop only [hw])]
  specialize t w
  rw [e,Scale.res_inv (by trop only [p]) (by trop only [p])] at t
  trop only [t]

lemma global_st (p q : Param) (h : p.θ = q.θ) :
    HasSt ((F.head p).nd (F.head q)^2) (dsq z.rankR p q) := by
  let s := z.torque.B
  have hs : s.Good gS := (torquePost z).B_good
  have t := F.sky_diag hs p q h
  rw [F.sky_eq,F.sky_eq,h,Arena.Obj.Iso.d] at t
  rw [← sq_ρ z.rankR_pos]
  change HasSt ((F.lamp s (std p)).nd (F.lamp s (std q))) _ at t
  have u := nd_stable (by trop only) ((F.land_box _ _).fits (by trop only))
    ((F.land_box _ _).fits (by trop only)) (F.land_lamp hs p) (F.land_lamp hs q)
  change (F.head p).nd (F.head q) ^ 2 =ₐ[z.main.G.res gS.v] _ at u
  rtrop only [u,t.pow 2]

lemma global_rate (G : Gear z.rankR) (v) :
    ∀ᶠ ε in Slow, ι (Swept.opt G) =ₐ[(z.main.G.res ε)⁻¹]
      ι z.rankR + ι G.m / 2 * (F.head (y v)).nd (F.head (G.east v)) ^ 2 := by
  let d := (F.head (G.east v)).nd (F.head (y v)) ^ 2
  let b := dsq z.rankR (G.east v) (y v)
  have t : d =ₐ[2] ι b := F.global_st _ _ rfl
  have w : (d - ι b).val ≺ 1 := by rtrop only [t]
  filter_upwards [slow_pace,slow_tiny' w] with ε p n
  rw [Swept.opt,←dsq_xy z.rankR_pos G.m v,cast_add,cast_mul,cast_div,cast_ofNat,
    Flag.nd_comm]
  have u : ι b =ₐ[(z.main.G.res ε)⁻¹] d := by rtrop only [p,n]
  exact (AlmostEq.refl _).add (u.mul_left (by rtrop only [p]))
