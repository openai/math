/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.SQ.Book.Valley

public import OAI.NumberTheory.RankCircuits.SQ.Book.Flash

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Bank

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {b : Bank k I}
section
variable {D : NSA.Obj.{3}} {n : D → b.Masks} {u : D → z.G.R} {P : D → k.space.Sub}
attribute [local rich] penalty_same_sum
attribute [local rich_unfold] charge scan

@[rich] theorem reward_pay (hm : Petit n) (hc : Petit u) (hp : Richly P) :
    Reward (fun i => b.pay (n i) (u i) (P i)) := by
  unfold pay; rich

@[rich] theorem reward_flash (hm : Petit n) (hc : Petit u) (hp : Richly P) :
    Reward (fun i => b.flash (n i) (u i) (P i)) := by
  have : 0 ≤ k.wick := by xrtrop only [k.wick_bounds]
  unfold flash; rich

end

variable [Soundness]

variable {M : b.Masks} {S : Finset I} {Z : k.space.Sub} {C : ℝˢ}

/-- Extend slope control from stable to arbitrary cuts by maximizing a
strictified, penalized utility. -/
theorem extend (h : b.Support S M) (q : b.Quiet M) (fixed : k.Fixed Z)
    {m : z.G.R} (m₀ : 0 ≤ m) (small : k.T.Mod m)
    (bound : ∀ P, k.Fixed P → b.pay M 0 P ≤ₐ[k.T.v] (b.pay M 0 Z + m * Z.delta P).val)
    (U) : b.pay M 0 U ≤ₐ[k.T.v] (b.pay M 0 Z + m * Z.delta U).val := by
  let f P := b.flash M 0 P - m * Z.delta P
  obtain ⟨P,opt⟩ : ∃ P, ∀ Q, f Q ≤ f P := by
    obtain ⟨p,_,e⟩ := (stocked_sub (fun _ : NSA.fixed Unit => k.space)).max (fun _ => f)
      (by unfold f; rich)
    exact ⟨_,e (std ())⟩
  unfold f at opt
  have safe : k.Safe P := by
    xrtrop only [opt ⊥, b.flash_bot M 0, m₀,small,k.dim_space,
      b.flash_sky (c := 0) (by rtrop) M P, k.sky_upper P]
  have stable : k.Fixed P := by
    apply spark_fixed
    intro d
    have drift : Z.delta (d.act P) ≤ₐ[k.J.v] Z.delta P := by
      have eq : (d.act Z).delta (d.act P) = Z.delta P := by
        rw [Sub.delta,d.leak,d.leak]; rfl
      xrtrop only [Z.delta_triangle (d.act Z) (d.act P),Z.delta_comm (d.act Z),d.fixed fixed,eq]
    have e := (Hom.id _).delta_stop_pass Z (d.act P) Z P
    simp only [Hom.id_stop, Hom.id_pass, inf_idem, sup_idem] at e
    have loss : m * (Z.delta (d.act P ⊓ P) + Z.delta (d.act P ⊔ P)) ≤ₐ[k.J.v]
        (2 * m * Z.delta P).val := by
      xrtrop only [m₀,small,drift,e]
    xrtrop -triggers only [loss,opt (d.act P ⊓ P),opt (d.act P ⊔ P),flash_drift h q 0 safe d]
  xrtrop -triggers only [bound P stable,opt U,b.flash_pay M 0 U,b.flash_pay M 0 P]

variable (b) in
include b in
/-- To get regularity it's enough to compare sky utility on fixed cuts. -/
theorem regular (fixed : k.Fixed Z) (nn : 0 ≤ C) (sm : k.f.Mod C)
    (bound : ∀ P, k.Fixed P → k.sky.d P ≤ₐ[k.T.v] k.sky.d Z + C * Z.delta P) :
    k.Regular C Z := by
  refine ⟨fixed,nn,sm,fun U => ?_⟩
  have e (P) : b.pay ⊤ 0 P = k.sky.d P := by simp
  have h := extend b.support_top b.quiet_top fixed (m := z.G.res C)
    (by xrtrop only [nn,sm]) (by xrtrop only [sm])
    (fun P p => by rw [e,e]; xrtrop only [bound P p,sm,k.dim_space]) U
  rw [e,e] at h
  xrtrop only [h,k.sky_d U,k.sky_d Z,sm,k.dim_space]

omit [Soundness] in
theorem sky_slope (r : k.Regular C Z) (P) :
    k.sky.d P ≤ₐ[k.T.v] (k.sky.d Z + z.G.res C * Z.delta P).val := by
  xrtrop only [r.bound P,r.small,k.sky_d P,k.sky_d Z,k.dim_space]

variable (b)
def slope (S : Finset I) (C : ℝˢ) := z.G.res C + ∑ i ∈ S, b.ν i

omit [Soundness] in
theorem slope_ok (p : 0 ≤ C) (m : k.f.Mod C) (S : Finset I) :
    0 ≤ b.slope S C ∧ k.f.Mod (b.slope S C) := by
  unfold slope
  constructor
  · exact add_nonneg (by xrtrop only [p,m]) (Finset.sum_nonneg fun i _ => by xrtrop only [b.ν_bounds i])
  · rw [Scale.R.val_add]
    apply Scale.Mod.add (by xrtrop only [m])
    vfocus_sum; intro i; xrtrop only [b.ν_bounds i]

variable {b}

omit [Soundness] in
theorem charge_sum (h : b.Support S M) (P) :
    (∑ i, b.charge M P i) = ∑ i ∈ S, b.charge M P i :=
  (Finset.sum_subset (Finset.subset_univ S) (by
    intro i _ hi; rw [charge,h.off hi,Sub.leak_top])).symm

theorem pay_slope (h : b.Support S M) (q : b.Quiet M) (r : k.Regular C Z) (U) :
    b.pay M 0 U ≤ₐ[k.T.v] (b.pay M 0 Z + b.slope S C * Z.delta U).val := by
  obtain ⟨p,m⟩ := b.slope_ok r.nonneg r.small S
  refine extend h q r.fixed p (by xtrop only [m]) (fun P e => ?_) U
  have t : (∑ i ∈ S, b.charge M Z i).val ≤ₐ[k.T.v]
      ((∑ i ∈ S, b.charge M P i) + (∑ i ∈ S, b.ν i) * Z.delta P).val := by
    vfocus_sum
    intro i
    xrtrop only [b.charge_le M r.fixed e i,delta_formula Z P,b.ν_bounds i]
  rw [pay,pay,charge_sum h,charge_sum h,slope]
  xrtrop -triggers (tier := 0) only [t,sky_slope r P]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Bank
