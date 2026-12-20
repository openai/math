/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Relay.Roundtrip
public import OAI.NumberTheory.RankCircuits.SQ.Route.Pool
public import OAI.NumberTheory.RankCircuits.Pool.Length

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}


def err (q : Sweep k I) (i j) := HitSide.lo.error (q.s j) (q.s i)

theorem err_eq (q : Sweep k I) (i j) :
    q.err i j =
      (q.s j).ell / (q.s i).ell +
      (q.s j).t / (q.s i).t +
      (q.s i).t / (hitRatio (q.s j) (q.s i) * (q.s j).t) +
      (hsqrt (hsqrt (hitRatio (q.s j) (q.s i))))⁻¹ / (q.s j).ell := rfl

def tolerance (q : Sweep k I) (i j) := z.G.res (q.err i j)

private theorem normal {κC : HX.Sig z.G} {C : HX z.G κC} {V : C.Obj} {Y : V.Flag} (b : Y.box q.A)
    (e : V.volumeUnit = V.dim) :
    Y.ntr = q.field.area (fun t => (Y.cut t).dim / V.volumeUnit) - q.A₀ := by
  have h : q.field.area (fun t => (Y.cut t).dim / V.volumeUnit) =
           q.field.area (fun t => (Y.cut t).dim) / V.volumeUnit := by
    focus_sum; intro; rfl
  rw [Flag.ntr_eq,h,q.field.trace b,← e,z.G.res_neg,← A₀]
  field_simp [V.volumeUnit_pos.ne']
  ring

variable {i j : I}


/-- Log-width controls distortion. -/
theorem width (s : Slot) : s.b / s.a - 1 ≼ s.ell := by
  rw [show s.b / s.a - 1 = s.b * s.nu / s.t by
    unfold Slot.nu
    field_simp [s.b_pos.ne',s.t_pos.ne',s.a_pos.ne']]
  xtrop

namespace Link

variable (l : q.Link i j)
include l

theorem tolerance_ok : UnitOf k (q.tolerance i j) (q.err i j) ∧ q.err i j ≺ 1 := by
  unfold tolerance err
  xrtrop only [q.good i,q.good j,l.cross.small]

theorem tol_live : k.Live (q.tolerance i j) := by xrtrop only [l.tolerance_ok]

omit l in theorem reads : HitSide.lo.Reads (q.s j) (q.s i) k.f := by
  exact ⟨(q.good_f j).1.2.2,(q.good_f j).2.1,(q.good_f i).1.2.2,(q.good_f i).2.1,(q.good_f j).2.2⟩

omit l in theorem logs (p : HPrime) (m : p ∈ q.links i j) : k.f.Mod p.log := by
  xtrop only [(z.hits_eligible m).num,q.good i,q.good j]


theorem distortion :
    z.G.res ((q.s j).b / (q.s j).a) - 1 ≼ q.tolerance i j := by
  have h : (q.s j).ell ≼ q.err i j := by rw [err_eq]; xtrop
  xrtrop only [width (q.s j),h,l.tolerance_ok]

theorem unit : (q.pool i j).unitView.mass = 1 := by
  rw [mass_unitView,← l.cross.pool_unit,div_self (volumeUnit_pos _).ne']

theorem volume :
    (q.pool i j).volumeUnit - q.μ i * q.ν j ≼ q.μ i * q.ν j * q.tolerance i j := by
  rw [l.cross.pool_unit,mul_comm (q.μ i)]
  have h : (q.pool i j).dim.val - (q.s j).nu * (q.s i).mu ≼
           (q.s j).nu * (q.s i).mu * q.err i j := l.cross.dim_pool_estimate
  xrtrop only [h,l.tolerance_ok,q.μ_ok i,q.ν_ok j]

private theorem margin {a : I} (R : CutMap (z.X (q.s a)) (q.pool i j))
    (h : ∀ {U}, k.Paid (q.s a) U →
          (R U).dim / (q.pool i j).volumeUnit - U.dim / (z.X (q.s a)).volumeUnit ≼
          q.tolerance i j) :
    Marginal R (q.tolerance i j) := by
  intro Y b pd
  rw [normal b (k.weftOK (q.good_f a)).unit_X,normal (b.map _) l.cross.pool_unit,sub_sub_sub_cancel_right]
  suffices
      q.field.area (fun t => ((R.map Y).cut t).dim / (q.pool i j).volumeUnit) -
       q.field.area (fun t => (Y.cut t).dim / (z.X (q.s a)).volumeUnit) ≼₊
      q.field.area (fun _ => q.tolerance i j) by
    rw [Span.area_const,z.G.res_neg,← A₀] at this
    xtrop only [this]
  focus_sum; intro t
  rw [CutMap.cut_map]
  exact ⟨h (pd.cut t),by xrtrop only [l.tol_live]⟩

theorem marginal_low : Marginal (q.poolL i j) (q.tolerance i j) :=
  l.margin _ (fun _ => l.cross.low_length_err _)

theorem marginal_high [Soundness] : Marginal (q.poolH i j) (q.tolerance i j) :=
  l.margin _ (fun pd =>
    l.cross.high_length_err (by xtrop only) reads logs (pd.stable (q.good_f i)))
end Link

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
