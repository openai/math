/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Margin
public import OAI.NumberTheory.RankCircuits.Assembly.Vault
public import OAI.NumberTheory.RankCircuits.VF.Moreau
public import OAI.NumberTheory.RankCircuits.Echo.Lighthouse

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


variable {F : Cab z}

theorem Lit.hoard [Soundness] [PassagePlus] [Tight]
    (r : F.Lit) (G : Gear z.rankR) (v) :
    ∀ᶠ ε in Slow, F.Hoard G v ε := by
  obtain ⟨s,h⟩ := needle_exists
  have low := Lit.margin G v r h
  have high := F.rich v
  have rate := F.global_rate G v
  filter_upwards [slow_pace,low,high,rate] with ε p floor rich tag
  refine ⟨p,rich,?_,tag⟩
  intro w hw B box
  have c : 0 ≤ std (G.m/2) := by standardize; linarith [G.hm]
  obtain ⟨A,a,e⟩ := (F.dawn_ret (ns_std (G.east v))).moreau (s:=s)
    (by trop only [h.good]) hw c (by trop only) (by trop only) (by trop only) box
  rw [Scale.res_std,cast_div,cast_ofNat] at e
  apply (floor A a).trans
  have t : 3*(cap)*z.torque.tax s / s.mu ≺ₐ[deskScale.v] 1 := by
    rw [Fixture.tax]
    trop -triggers only [h.tiny,z.torque.K_bounds,s.mu_pos, show 2 ≤ deskScale.v by trop only]
  have u (x y : z.main.G.R) (a : ℝˢ) (n : a ≺ₐ[deskScale.v] 1)
      (b : x ≤ₐ[z.main.G.res z.torque.f.v] y + z.main.G.res a) :
      x ≤ₐ[(z.main.G.res ε)⁻¹] y := by rtrop only [p,n,b]
  exact u _ _ _ t e

variable {G : Gear z.rankR} {v : ℝ}

theorem Hoard.sectionFloor (h : F.Hoard G v ε) :
    SectionFloor z deskScale ε (std G.m) (F.ret (std (G.east v))) (F.head (y v)) := by
  intro w hw B box
  let d := (F.head (y v)).nd (F.head (G.east v))
  let e := B.nd (F.land w (G.east v))
  have t : z.torque.height (F.head (y v)) + ι G.m / 2 * d ^ 2 ≤ₐ[(z.main.G.res ε)⁻¹]
      sectionCost z w B + ι G.m / 2 * e ^ 2 :=
    (((h.rich _ (torquePost z).len).add (AlmostLE.refl _)).trans h.global.symm.le).trans
      (h.keep w hw B box)
  unfold Eng.prox
  rw [mul_div_right_comm, mul_div_right_comm]
  change (z.torque.height (F.head (y v))).val + (ι G.m).val / 2 * d.val ^ 2 ≤ₐ[deskScale.v]
      (sectionCost z w B).val + (ι G.m).val / 2 * e.val ^ 2 + ε ^ 3
  rtrop only [t,h.pace]
