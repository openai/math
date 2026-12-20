/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Cabinet.Fee
public import OAI.NumberTheory.RankCircuits.MW.Stage.Height

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Cabinet

open Square NSA Growth
open scoped Igneous

set_option synthInstance.maxSize 4096

variable (C : Cabinet)


namespace Inbox
open Divisor Real
variable {K : Type} [Field K] [NumberField K]
  {Ω L : Type} [Fintype L] [DecidableEq L] (s : Spectral.Spectrum K L Ω)

def extra : Divisor K := arch (2*log s.den) - prin (s.den:K)

private theorem base : arch (log s.den) ≤ extra s := by
  have n : (s.den:K) ≠ 0 := Nat.cast_ne_zero.mpr s.den_pos.ne'
  have paid : (arch (log s.den)).Cost (s.den:K) := by
    refine cost_arch.mpr ⟨isIntegral_natCast _,fun _ => ?_⟩
    simp [exp_log (Nat.cast_pos.mpr s.den_pos)]
  rw [extra, two_mul, map_add, le_sub_iff_add_le]
  exact add_le_add le_rfl ((cost_iff n).mp paid)

theorem extra_nn : 0 ≤ extra s :=
  le_trans (by simpa using arch_mono (log_nat_nonneg s.den)) (base s)

theorem deliver {D : Divisor K} {x : Ω → K} (p : ∀ i, D.Cost (x i)) (n : s.mat x ≠ 0) :
    0 ≤ (D + extra s).deg ∧ ∀ t : ℝ, ∀ a : K,
      0 ≤ t → (arch t - (D + extra s)).Cost a →
        Integral (a • s.mat x) ∧ rowHt (a • s.mat x) ≤ t := by
  obtain ⟨i,h⟩ : ∃ i, x i ≠ 0 := by
    by_contra! g; rw [show x = 0 by funext j; exact g j,map_zero] at n; contradiction


  refine ⟨((p i).mono (le_add_of_nonneg_right (extra_nn s))).deg_nonneg h,?_⟩
  intro t a t0 pay
  have d : (s.den : K) ≠ 0 := Nat.cast_ne_zero.mpr s.den_pos.ne'
  constructor
  · rw [show a = (s.den : K) * ((s.den : K)⁻¹ * a) by rw [← mul_assoc,mul_inv_cancel₀ d,one_mul]]
    apply s.den_smul_int
    intro j
    have c : (arch (t - 2 * log s.den)).Cost ((s.den : K)⁻¹ * a * x j) := by
      refine (((cost_prin (s.den:K)⁻¹).mul pay).mul (p j)).mono ?_
      rw [extra,map_sub,prin_inv]; exact le_of_eq (by abel)
    exact (cost_arch.mp c).1
  · by_cases k : a = 0
    · simpa [k,rowHt_zero]
    have c j : (arch (t - log s.den)).Cost ((a • x) j) := by
      refine (pay.mul (p j)).mono ?_
      rw [map_sub]
      calc
        _ = arch t - extra s := by abel
        _ ≤ _ := sub_le_sub_left (base s) _
    have t₀ : 0 ≤ t - log s.den := by simpa using (c i).deg_nonneg (mul_ne_zero k h)
    rw [← map_smul]
    exact (s.rowHt_spec t₀ (fun j => (cost_arch.mp (c j)).2)).trans_eq (by abel)

end Inbox

open HX HX.Obj Tariff
open scoped Stage.Bounds

@[internal] def extra : Tariff C.k := arch (2*hlog (den C.rack)) - prin (C.k.nn (den C.rack))

variable {C} {x : C.Line} {D D' R : Tariff C.k}

attribute [local instance] Fintype.ofFinite

theorem Sign.ship (p : C.Sign D x) : Ship (z:=C.z) (D+C.extra) (C.mat x) := by
  intro n
  have np := C.toSettings.n_pos
  standardize with n p np
  classical
  obtain ⟨a,b⟩ := Inbox.deliver _ p n
  refine ⟨a,fun t y h k => ⟨(b t y h k).1,?_⟩⟩
  exact div_le_div_of_nonneg_right (b t y h k).2 (by positivity)

variable (S : Stage C.z)

theorem spare_extra : S.Spare C.extra := by
  constructor
  · standardize
    classical
    exact Inbox.extra_nn _
  · unfold Stage.amount extra
    rw [deg_sub,deg_arch,deg_prin]
    trop [C.loss]

theorem spare_post : S.Spare (post C.E 0) :=
  ⟨post_nn _ le_rfl, by unfold Stage.amount; trop [C.post_zero_tiny]⟩

variable {S}

theorem Sign.gentle (m : S.Modest D) (p : C.Sign D x) : C.Quiet S.k.f x := by
  refine p.quiet ?_
  change S.k.f.Mod (S.band D.posD)
  trop only [m.pos,S.amount_eq D.posD]

theorem Sign.soft (m : S.Modest D) (p : C.Sign D x) : C.Soft x :=
  (p.gentle m).mono (by trop)

variable [PlaceAPI] [SQ.Passage]

theorem Sign.send (d : S.Modest D) (e : S.Modest D') (r : S.Spare R)
    (p : C.Sign (D'-D+R) x) : (S.adel D).Flow (S.adel D') (C.listen S.s x) := by
  have m := (e.sub d).add r.modest
  have a := spare_extra S
  rw [listen_ver S.live (p.soft m) ((m.add a.modest).cheap p.ship)]
  exact S.adel_flow d e (r.add a) (by rw [← add_assoc]; exact p.ship)

theorem Sign.transfer (d : S.Modest D) (e : S.Modest D')
    (p : C.Sign (D'-D) x) : (S.adel D).Flow (S.adel D') (C.listen S.s x) :=
  Sign.send d e S.spare_zero (by rwa [add_zero])


theorem free_probe (S : Stage C.z) (x : C.Loop) {t} (b : Blue t) :
    S.Free C.u (C.play S.s (C.probe x t)) :=
  S.free_ver (C.probe_ver S.live x b) (by trop) le_rfl (by trop [C.price_probe x b])

theorem rest (S : Stage C.z) {F : S.V.Flag} {c}
    (p : 0 ≤ c) (m : S.r.Mod c) (w : F.box c) (a : S.height F ≼ₐ[S.D.r] 1) :
    C.Rest S.s F S.r S.k.f where
  live := S.live
  gap := by trop
  scalar b h := by
    unfold fee
    rw [listen_const S.live (by trop)]
    have cost := Stage.scalar_price (z:=C.z) b
    rw [add_div] at cost
    have t := S.scalar_fee w p m a (a:=b) (by trop [C.hurdle_tiny])
    rw [Levy.loss_cost] at t
    exact t
