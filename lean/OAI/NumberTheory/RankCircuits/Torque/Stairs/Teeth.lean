/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Hot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth ScaleSeq Stairs HX HX.Obj
set_option synthInstance.maxSize 4096

namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z : Station) (s : Slot)

@[internal] def teeth (r : ℝˢ) := hnceil (z.n * (r*s.t))

@[simp] lemma teeth_zero : z.teeth s 0 = 0 := by unfold teeth; standardize; simp

@[simp] lemma teeth_one : z.teeth s 1 = s.m z.n := by unfold teeth; rw [one_mul]; standardize; rfl

lemma teeth_mono : Monotone (z.teeth s) := by
  intro r q e
  exact (show Monotone hnceil by intro a b e; standardize with e; exact Nat.ceil_mono e)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e (by trop)) (by trop))

lemma teeth_ceil {r} (hr : 0 ≤ r) :
    z.n * (r*s.t) ≤ (z.teeth s r : ℝˢ) ∧
    (z.teeth s r : ℝˢ) < z.n * (r*s.t)+1 := by
  have h : 0 ≤ (z.n:ℝˢ) * (r*s.t) := by trop
  unfold teeth
  standardize with h
  exact ⟨Nat.le_ceil _,Nat.ceil_lt_add_one h⟩

lemma thin_teeth {r} (hr : StairFrac r) :
    s.thin r ≤ z.notch s (z.teeth s r) := by
  rw [Slot.le_def,s.thin_I,notch_I,HB.subset]
  refine ⟨⟨le_rfl,le_rfl⟩,?_⟩
  rw [s.thin_t hr,z.notch_t,le_min_iff,le_div_iff₀' (by trop)]
  exact ⟨mul_le_of_le_one_left (by trop) hr.2.le,
    (z.teeth_ceil s hr.1.le).1.trans (le_max_left ..)⟩

variable {s} (hs : z.Live s)
include hs

lemma thin_teeth_mu {r} (hr : StairFrac r) :
    z.G.res (s.thin r).mu = z.G.res (z.notch s (z.teeth s r)).mu := by
  have l := ((Slot.le_def ..).mp (z.thin_teeth s hr)).2
  have u : (z.notch s (z.teeth s r)).t ≤ (s.thin r).t + 1/z.n := by
    rw [z.notch_t]
    refine le_trans (min_le_right ..) ?_
    rw [div_le_iff₀' (by trop),mul_add,mul_div_cancel₀ _ (by trop),s.thin_t hr]
    exact max_le (z.teeth_ceil s hr.1.le).2.le (by trop)
  have m := hs.mono (s.thin_le r)
  have n := hs.mono (z.notch_le s (z.teeth s r))
  simp only [Slot.mu,Slot.ell,s.thin_I,notch_I]
  have e : z.G.res (s.thin r).t = z.G.res (z.notch s (z.teeth s r)).t := by rtrop
  rw [Scale.res_mul (by trop) (by trop),Scale.res_mul (by trop) (by trop),e]


lemma suffixX_teeth {r} (hr : StairFrac r) :
    z.suffixX s r = (z.res s (z.notch s (z.teeth s r))).ker := by
  symm
  refine HX.Obj.Sub.eq_of_le_of_dim_ge
    (ker_le (z.res_comp hs (z.notch_le s (z.teeth s r)) (z.thin_teeth s hr))) ?_
  have e := z.notch_le s (z.teeth s r)
  rw [z.suffixX_dim hs hr,ker_dim (z.res_surj hs e),z.dim_X hs,z.dim_X (hs.mono e),
    ←z.thin_teeth_mu hs hr,s.res_thin hr (by trop)]
  exact le_of_eq (by ring)

lemma rampX_cut (x : ℝˢ) :
    (z.rampX s).cut x = (z.res s (z.notch s (z.teeth s (point z.G x)))).ker := by
  rcases (z.rampX_follows hs).cases x with ⟨e,k⟩|⟨e,k⟩|⟨e,k⟩
  · rw [k,e,z.teeth_zero]
    symm
    apply HX.Obj.Sub.eq_of_le_of_dim_ge le_top
    rw [ker_dim (z.res_surj hs (z.notch_le s 0)),z.dim_X (hs.mono (z.notch_le s 0)),z.notch_zero_mu]
    simp
  · rw [k,e,z.teeth_one,z.notch_full _ le_rfl,z.res_self hs];ext;simp
  · rw [k,z.suffixX_teeth hs e]
