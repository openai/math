/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Keyhole
public import OAI.NumberTheory.RankCircuits.Assembly.Note

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open Param ScaleSeq Filter

section
omit [PlaceAPI]

theorem Macro.limp {s : Slot} {ω} (m : Macro ω s) (w : s.t ≼ s.a * s.ell) :
    Limp s := by
  refine ⟨m.1,m.2.2,?_⟩
  have e : s.ell * hlog (2/s.ell) ≺ 1 := by
    have n : Near s.ell 0 := near_real.mpr (by
      rw [std_zero]; trop)
    have a : s.ell * hlog (2/s.ell) = s.ell*hlog 2 - s.ell*hlog s.ell := by
      standardize
      rw [Real.log_div (by norm_num) s.ell_pos.ne',mul_sub]
    have t := n.map Real.continuous_mul_log.continuousAt
    have e₂ : HasSt (hlog 2) (Real.log 2) := by
      rw [show hlog 2 = std (Real.log 2) by standardize; rfl]; exact .of_std _
    have e₃ : s.ell * hlog s.ell =ₐ[2] 0 := by
      rw [show s.ell * hlog s.ell = hmap (fun x => x * Real.log x) s.ell by standardize; rfl]
      simpa using t.almost
    rw [a]
    trop [e₂.bdd]
  rw [Slot.self]; trop


/-- Particular slot condition for angular probe. -/
@[trop_unfold] def Pearl (ω : ℝˢ) (s : Slot) :=
  ω⁻¹ ≤ s.ell ∧ s.ell ≺ 1 ∧ ω⁻¹ ≤ s.a ∧ s.a ≤ ω ∧ s.t = s.a * s.ell

theorem Pearl.macro' {ω} {s : Slot} (m : Pearl ω s) (hm : 1 ≺ₐ[ω] yard.v) :
    Macro ω s := by trop

end

namespace Cab
variable {p : HPrime} {F : Cab z} {s : Slot} {h : Camp.main.G.R}

abbrev localBar (z : Archive) (s : Slot) (p) (h) := z.main.barDy s p .canon h

theorem PAS.near_afterglow (r : F.PAS) (m : LeanBand s)
    (hp : z.main.Has p) (d : Thick z h)
    (sh : Sheet z.rankR (F.afterglow s p h))
    {u v : HParam} (hu : NS u) (hv : NS v) :
    ((localBar z s p h (F.orbit s u)).nd (localBar z s p h (F.orbit s v)) ^ 2).val
      =ₐ[2] HParam.dsq (std z.rankR) u v := by
  let f (a : HParam) := (localBar z s p h (F.orbit s a)).unitPt

  have close {a : HParam} {a'} (n : Near a a') : (f a).d (f (std a')) ≺ 1 := by
    have t := r.near_sky m n
    have k : (f a).d (f (std a')) ≤ (F.orbit s a).unitPt.d (F.sky s a') :=
      thick_nd hp m.1 d _ _ _
    trop
  obtain ⟨a,A⟩ := hu
  obtain ⟨b,B⟩ := hv
  have st : HasSt ((f u).d (f v)) (ρ z.rankR a b) := by
    have e : HasSt ((f (std a)).d (f (std b))) _ := sh a b
    trop [close A,close B,(f u).abs_d_sub_pair (f (std a)) (f v) (f (std b))]
  have e := st.pow 2
  rw [sq_ρ z.rankR_pos] at e
  exact AlmostEq.trans (HasSt.val.mpr e)
    (AlmostEq.symm (HParam.dsq_near (.of_std z.rankR) A B))

theorem Lit.pearl [SQ.Passage] [SQ.PassagePlus] (r : F.Lit) :
    ∀ᶠ ω in Swell, ∀ (p : Nat.Primes), p ∉ z.E.bad → ∀ s, Pearl ω s →
    ∀ h, Thick z h → ∀ x, (x ≼ 1) →
      2*x^2 - 4*|x|^3 ≤ₐ[2]
        ((localBar z s (std p) h (F.dart s x)).nd
          (localBar z s (std p) h (F.lamp s y₀)) ^ 2).val := by

  filter_upwards [swell_lt yard (by trop),r.macroscopic] with ω m k
  intro p hp s pearl h d x hx
  have a := pearl.macro' m
  have b := r.afterglow hp (a.limp (by trop)) d (k s a)
  rw [← F.dart_zero (by trop [a.1]),dart_orbit,dart_orbit]
  apply AlmostLE.trans _ (r.pas.near_afterglow a.narrow (std_has z p) d b
    (ns_turn hx) (ns_turn (by trop))).symm.le
  have e := (turnD_bounds (std z.rankR) x 0).1
  rw [sub_zero] at e
  exact .of_le e
