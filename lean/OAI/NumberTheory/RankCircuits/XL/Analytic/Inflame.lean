module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Spool

/-!
# Representatives and fiber API

Assembly under the two modular-analytic and germ inputs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto FieldChart
open Nat (Primes)
open UpperHalfPlane Filter
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped Manifold


variable [Weighted] [Germs]

theorem candles : Candles where
  toGlobe := globe
  toPassive := passive
  rep {p K w N k} hN hw hk h := by
    have : NeZero N := ⟨by omega⟩
    have := returnLaw
    obtain ⟨_,s⟩ := shield_for hN hw hk
    obtain ⟨x,B,b⟩ := s.bottom
    refine ⟨x,b.rep,b.horiz,based_of_fixed (fun σ hσ => ?_),b.light,b.clean⟩
    have d := b.diag σ
    rw [furl_eq,cxCV_diag,h σ hσ] at d
    exact d.unique hN b
  root _ _ hn _ hx hl := by
    obtain ⟨F,r⟩ := Rooted.make hn hx hl
    refine ⟨_,F,r.holo,r.root,r.lace.read hx.mem hl r.root,
      r.lace.expands.has.hasSum r.period r.holo,fun γ hγ hu τ => ?_⟩
    rw [← sgQ_smul]
    refine r.parabolic (sg_mem hγ) (z := ↑(0 : ℚ)) ?_ τ
    have e : (sgQ γ).m.b = 0 := by simp [hu]
    have h : (sgQ γ).m.d ≠ 0 := fun hd => ((sgQ γ).m.det.ne_zero)
      (by rw [GL2.val_det,e,hd,mul_zero,zero_mul,sub_self])
    rw [QG.smul_zero,Auto.ratio_ne_zero _ h,e,zero_div]
  wick hK := by
    have r := (bar_haupt (show Pedestal 3 from Or.inl rfl)).inv
    exact ⟨_,r.light,r.mem hK,r.ne,by simpa only [sgAct_one] using r.zero_lt⟩

theorem fiberAPI : FiberAPI where
  toCandles := candles
  edge_gauss hb _ _ hv hq _ ht := edge_safe hb hv hq ht
  cusp_packet hb _ _ hv hq _ _ d _ hK _ ht := by
    have := hb.nz; exact packet hb hv hq d hK ht
  tame hb _ _ hv _ d hq _ hK _ ha h := detect_tame hb hv d hq hK ha h
  tooth_action hb _ hq n T _ _ ha hk := by
    have := hb.nz; exact teeth_action hb hq n T ha hk
  tooth_gauss hb _ _ hv hq n S T _ _ ha := by
    have := hb.nz; exact teeth_action_gauss hb hq hv n S T ha

end OAI.NumberTheory.RankCircuits.XL.Analytic
