/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.SQ.Passage
public import OAI.NumberTheory.RankCircuits.MW.Desk.Balance
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

/-- Parameters. At price scale `N = z.n / u`, an arithmetic cost of
1 corresponds to log-cost N. Degree is normalized by multiplying by
`u / s.nu`, length by `1 / s.mu`.

The error scale `r` may be much coarser than SQ, to accommodate the
thin slot. Typically still finer than other problem parameters.
-/
structure Stage (z : Station) where
  k : SQ.Setup z
  s : Slot
  u : ℝˢ
  r : Scale
  gaps : ⊥ < r ∧ r < k.f
  good : s.Good k.f
  unit : 0 < u ∧ k.f.Mod u ∧ k.f.Mod u⁻¹
  thin : (s.ell ≺ₐ[r.v] 1) ∧ ((u / s.nu) * s.self ≺ₐ[r.v] 1)

namespace Stage

variable {z : Station} (S : Stage z)

def N := (z.n : ℝˢ) / S.u

theorem r_info : 1 ≺ S.r.v ∧ S.r < S.k.f := by trop [S.gaps]

theorem t_info : 0 < S.s.t ∧ S.s.Good S.k.f := ⟨Slot.t_pos _, S.good⟩

namespace Bounds
attribute [scoped trop_trigger u] unit
attribute [scoped trop_trigger Slot.t] t_info
attribute [scoped trop_trigger Scale.v] r_info
attribute [scoped trop_unfold] N
end Bounds
open scoped Bounds

theorem N_pos : 0 < S.N := by trop
theorem N_high : 1 ≺ₐ[z.G.v] S.N := by trop
theorem live : z.Live S.s := by trop [S.good]
theorem ok : S.s.Mod z.u := by trop [S.good]

theorem thin_t : S.u * S.s.t ≺ₐ[S.r.v] 1 := by trop [S.thin]
theorem thin_mu : S.u * S.s.mu ≺ₐ[S.r.v] 1 := by trop [S.thin_t]

def m := S.u / S.s.nu

theorem m_info : 0 < S.m ∧ S.k.f.Mod S.m ∧ S.k.f.Mod S.m⁻¹ := by
  unfold m; trop

theorem release (x : ℝˢ) : S.m * (x * S.s.nu) = S.u * x := by
  cash only [S.s.nu_pos] unfold [m]

theorem scales :
    ⊥ < S.r ∧ S.r < S.k.f ∧ S.k.f < z.u ∧ z.u < z.r ∧ z.r < z.G := by trop

namespace Bounds
attribute [scoped trop_trigger m] m_info
end Bounds


/-- Cold space. -/
abbrev V := z.X S.s

/-- Desk, with normalized slope k.f, so Lipschitz control adequate
for k.f-scale relaxation even if k.f is much finer than r. -/
def D : Desk S.k.curve where
  r := z.G.res S.r.v
  r_limit := by change z.r.Mod _; rtrop
  unit := z.G.res S.s.mu
  unit_good := by change _ ∧ z.r.Mod _ ∧ z.r.Mod _; rtrop
  mult := z.G.res S.m
  mult_good := by change _ ∧ z.r.Mod _ ∧ z.r.Mod _; rtrop
  k := ⟨(z.G.res S.k.f.v / z.G.res S.m / z.G.res S.s.mu),
    by rtrop, by change _ ≤ z.G.res z.h.v; rtrop⟩
  high := by
    change 1 ≺ₐ[z.G.res S.r.v] _ * (z.G.res S.k.f.v / z.G.res S.m / z.G.res S.s.mu) * _
    rtrop

theorem r_def : S.D.r = z.G.res S.r.v := rfl
theorem unit_def : S.D.unit = z.G.res S.s.mu := rfl
theorem mult_def : S.D.mult = z.G.res S.m := rfl

namespace Bounds
attribute [scoped trop_trigger Desk.r] r_def
attribute [scoped trop_trigger Desk.unit] unit_def
attribute [scoped trop_trigger Desk.mult] mult_def
end Bounds

theorem slope_def : S.D.slope = z.G.res S.k.f.v := by
  unfold Desk.slope
  change S.D.mult * (z.G.res S.k.f.v / S.D.mult / S.D.unit) * S.D.unit = _
  field_simp [S.D.mult_pos.ne', S.D.unit_pos.ne']

namespace Bounds
attribute [scoped trop_trigger Desk.slope] slope_def
end Bounds

theorem dim : S.V.dim = S.D.unit := z.dim_X S.live
theorem dim_pos : 0 < S.V.dim := by rw [S.dim]; exact S.D.unit_pos
theorem len : S.D.len (⊤ : S.V.Sub) = 1 := by
  simp only [Desk.len, Sub.dim_top, S.dim, div_self S.D.unit_pos.ne']

/-- Width x. -/
def arc (x : ℝˢ) : S.D.Label S.V := ⟨_, S.k.body S.s x, Iso.refl _⟩

@[legal] theorem legal_arc : Legal S.arc := by unfold arc; legal

abbrev base := S.arc 0

theorem raw (x) (U) :
    (S.arc x).raw U = S.D.mult * (S.k.body S.s x).d U := by
  simp [arc,Desk.Label.raw]

theorem tax : S.m * S.k.tax S.s ≺ₐ[S.r.v] 1 := by
  unfold m SQ.Fixture.tax
  trop [S.thin]

theorem normalized (x : z.G.R) : (S.D.mult * x).val =ₐ[S.r.v] S.m * x.val := by
  xrtrop only [(S.D.mult.val-S.m)*x.val]

theorem absorb {x : z.G.R} {b : ℝˢ}
    (h : x.val ≤ₐ[S.k.f.v] b) (e : S.m * b ≤ₐ[S.r.v] 0) : S.D.mult * x ≤ₐ[S.D.r] 0 := by
  have g : S.m*x.val ≤ₐ[S.r.v] 0 := by
    xtrop -triggers only [h,e,S.scales,S.m_info,S.m*(b-x.val)]
  rtrop only [g,S.normalized x,S.r_def,S.scales]

variable [SQ.Passage]

theorem raw_upper (U : S.V.Sub) : S.base.raw U ≤ₐ[S.D.r] 0 := by
  rw [raw]
  refine S.absorb (S.k.body_upper S.good (x:=0) (by trop) U) ?_
  simpa only [max_self,zero_mul,add_zero] using
    show S.m * S.k.tax S.s ≤ₐ[S.r.v] 0 by trop -triggers only [S.tax]

theorem balanced : S.base.Balanced 0 where
  len := by rw [S.len]; rtrop -triggers
  price := by rtrop -triggers
  upper U := by rw [zero_mul]; exact S.raw_upper U
  top := by
    rw [zero_mul]
    refine (S.raw_upper ⊤).antisymm ?_
    rw [raw, Bundle.d_top]
    have h := S.k.body_vol_lower S.good (x:=0) (by trop)
    rw [zero_mul, add_zero] at h
    have g : 0 ≤ₐ[S.r.v] S.m*(S.k.body S.s 0).vol.val := by
      xtrop -triggers only [h,S.m_info,S.scales,S.release S.s.mu,S.thin_mu,
        S.m*((S.k.body S.s 0).vol.val+(S.s.mu*S.s.nu))]
    rtrop only [g,S.normalized (S.k.body S.s 0).vol,S.r_def,S.scales]

end Stage
end OAI.NumberTheory.RankCircuits.MW
