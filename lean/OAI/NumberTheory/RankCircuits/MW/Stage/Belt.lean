/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Stage.Station
public import OAI.NumberTheory.RankCircuits.MW.Desk.Shrink

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Stage

variable {z : Station} (S : Stage z)

open Desk
open scoped Bounds

/-- A payment due at an auxiliary prime. -/
structure Loan where
  p : HPrime
  has : z.Has p
  near : ¬ S.k.Remote p
  ratio : S.k.coat p = .ratio
  e : ℕˢ
  small : S.r.Mod (S.u * z.fare p e)

namespace Loan

variable {S} (L : S.Loan)

def x := z.fare L.p L.e
def price := S.u * L.x
def bill := z.G.res L.price

attribute [local trop_trigger hintCast] hintCast_hnatCast

theorem x_nn : 0 ≤ L.x := by unfold x; trop
theorem price_nn : 0 ≤ L.price := by unfold price; trop [L.x_nn]
theorem price_mod : S.r.Mod L.price := L.small
theorem x_mod : S.k.f.Mod L.x := by unfold x; trop only [L.small]

theorem load_mod : z.d.Mod (z.load L.e) := by trop only [L.small]

theorem issue {p : HPrime} (hp : z.Has p) (hn : ¬ S.k.Remote p)
    (hr : S.k.coat p = .ratio) {c} (c₀ : 0 ≤ c) (cm : S.r.Mod c) :
    ∃ L : S.Loan, L.p = p ∧ c ≤ L.price ∧ L.price =ₐ[S.r.v] c := by
  let a := S.u * p.log / z.n
  have ap : 0 < a := by dsimp [a]; trop
  have atiny : a ≺ₐ[S.r.v] 1 := by dsimp [a]; trop
  let e := hnceil (c/a)
  have ce : c ≤ (e : ℝˢ)*a ∧ (e : ℝˢ)*a < c + a := by
    dsimp [e]
    standardize with c₀ ap
    exact ⟨(div_le_iff₀ ap).mp (Nat.le_ceil _),
      (lt_div_iff₀ ap).mp (by
        rw [add_div,div_self ap.ne']
        exact Nat.ceil_lt_add_one (by positivity))⟩
  have eq : (e : ℝˢ) * a = S.u * z.fare p e := by
    rw [Params.fare,hintCast_hnatCast]; dsimp [a]; ring
  have through : (e : ℝˢ)*a =ₐ[S.r.v] c := by trop -triggers
  have mod : S.r.Mod ((e:ℝˢ)*a) := by trop -triggers
  rw [eq] at ce through mod
  exact ⟨⟨p,hp,hn,hr,e,mod⟩, rfl, ce.1, through⟩

end Loan

theorem squeeze {v} (va : S.s.a ≤ v) (vb : v ≤ S.s.b) :
    S.s.mu / v / S.s.nu =ₐ[S.r.v] 1 := by
  have a := S.s.a_pos
  have l := S.s.nu_bounds
  have n := S.s.nu_pos
  have m := S.s.mu_pos
  have eq : (S.s.mu / S.s.a - S.s.mu / S.s.b) / S.s.nu = S.s.ell := by
    apply (div_eq_iff n.ne').mpr
    rw [Slot.mu,Slot.nu]
    ring
  have bd : |S.s.mu / v / S.s.nu - 1| ≤ S.s.ell := by
    have av : S.s.mu / v ≤ S.s.mu / S.s.a := div_le_div_of_nonneg_left m.le a va
    have bv : S.s.mu / S.s.b ≤ S.s.mu / v := div_le_div_of_nonneg_left m.le (a.trans_le va) vb
    rw [←eq,← div_self n.ne', ←sub_div, abs_div, abs_of_pos n]
    refine div_le_div_of_nonneg_right ?_ n.le
    cash only [av,bv,l]
  trop -triggers only [bd,S.thin]


namespace Loan

variable {S} (L : S.Loan)

theorem bill_nn : 0 ≤ L.bill := by unfold bill; rtrop only [L.price_nn,L.price_mod]
theorem bill_mod : L.bill ≼ₐ[S.D.r] 1 := by unfold bill; rtrop only [L.price_mod]

/-- Universal width squeeze. -/
theorem unit_roll {v} (va : S.s.a ≤ v) (vb : v ≤ S.s.b) :
    S.D.mult * z.G.res (L.x/v) * S.D.unit =ₐ[S.D.r] L.bill := by
  rw [S.mult_def, S.unit_def]
  have xv : z.G.Mod (L.x/v) := by trop only [L.x_mod,va,vb,S.good]
  have m : z.G.Mod S.m := by trop
  rw [←Scale.res_mul m xv, ←Scale.res_mul (by trop only [m,xv]) (by trop)]
  have eq : S.m * (L.x/v) * S.s.mu = L.price * (S.s.mu/v/S.s.nu) := by
    unfold Stage.m price; ring
  rw [eq,bill]
  have cv := (S.squeeze va vb).mul_left L.price_mod
  rw [mul_one] at cv
  rtrop only [cv,L.price_mod]

theorem roll {v} (va : S.s.a ≤ v) (vb : v ≤ S.s.b) (U : S.V.Sub) :
    S.D.mult * (z.G.res (L.x/v) * U.dim) =ₐ[S.D.r] L.bill * S.D.len U := by
  have e : U.dim = S.D.unit * S.D.len U := by
    rw [Desk.len, mul_div_cancel₀ _ S.D.unit_pos.ne']
  rw [e,←mul_assoc,←mul_assoc]
  exact (L.unit_roll va vb).mul_right
    (by trop -triggers only [S.D.len_nn U,S.D.len_top U,S.len])

abbrev patch := S.k.coat.twist L.p L.e

theorem ready : S.k.Ready L.patch :=
  S.k.ready_coat.twist L.near L.load_mod

theorem under : z.Under S.s L.patch S.k.coat := by
  intro p hp
  rw [patch,Swatch.twist_at]; split
  · exact z.sub_twist ..
  · exact z.sub_refl ..

abbrev i (p) := z.changeY S.s p (L.patch p) (S.k.coat p)

theorem active : L.p ∈ S.k.roof.pays := (S.k.pays_iff _).mpr ⟨L.has,L.near⟩

theorem away (p) (hp : p ∈ S.k.roof.pays) (ne : p ≠ L.p) : (L.i p).Surjective := by
  have hp := (S.k.pays_iff _).mp hp
  rw [i,patch,Swatch.twist_at_ne _ ne,z.changeY_self S.live hp.1
    (S.k.ready_coat.worn _ hp.1)]
  intro _ y; exact ⟨y, by simp⟩

theorem shrink (t) :
    (S.k.body S.s t).Shrink (S.k.slot S.s t L.patch) L.i :=
  S.k.slot_shrink S.live t L.ready S.k.ready_coat L.under

theorem range : (L.i L.p).range = (z.powY S.s L.p (S.k.coat L.p) L.e).range := by
  have v := L.ready.worn L.p L.has
  rw [patch, Swatch.twist_at_self] at v
  rw [i,patch,Swatch.twist_at_self,
      z.range_powY S.live L.has (S.k.ready_coat.worn L.p L.has) v]

theorem fee (t) (U : S.V.Sub) :
    (S.k.body S.s t).fee L.i U =
      ((S.k.body S.s t).red L.p U).leak (z.powY S.s L.p (S.k.coat L.p) L.e).range := by
  rw [← L.range]
  change _ = (S.k.body S.s t).wear L.i U L.p
  refine Eq.trans ?_ (Scale.sumOn_spike _ L.active _)
  apply Scale.sumOn_congr _ ((L.shrink t).legal_wear_p U) (by legal)
  intro p hp
  split
  next e => rw [e]
  next ne => rw [Bundle.wear,(L.away p hp (Ne.symm ne)).range]; simp

theorem roll_leak (t) (U : S.V.Sub) {v} (va : S.s.a ≤ v) (vb : v ≤ S.s.b) :
    S.D.mult * ((S.k.body S.s t).red L.p U).leak
      ((z.Y S.s L.p (S.k.coat L.p)).rollIm (z.G.res (L.x/v)))
        =ₐ[S.D.r] L.bill * S.D.len U := by
  have h := S.k.roof.only L.active
  have k : 0 ≤ z.G.res (L.x/v) ∧ z.G.res (L.x/v) ≤ z.G.res S.k.roof.bar := by
    change _ ∧ _ ≤ z.G.res z.bar
    rtrop only [va,vb,S.good,L.x_mod,L.x_nn]
  rw [((S.k.body S.s t).free_red h U).leak_rollIm ((S.k.body S.s t).free h),
      max_eq_left k.1,min_eq_left k.2]
  exact L.roll va vb U

theorem thin_fee (t) (U : S.V.Sub) :
    S.D.mult * (S.k.body S.s t).fee L.i U =ₐ[S.D.r] L.bill * S.D.len U := by
  rw [L.fee]
  have hm := S.k.ready_coat.worn L.p L.has
  have ff : (S.k.coat L.p).flag = 0 := by rw [L.ratio,Mode.flag, ite_eq_left]; rfl
  apply AlmostLE.antisymm
  · refine AlmostLE.trans ?_ (L.roll_leak t U le_rfl S.s.lt.le).le
    refine AlmostLE.of_le (mul_le_mul_of_nonneg_left (Sub.leak_anti_right _ ?_) S.D.mult_pos.le)
    apply z.le_powY_range S.live L.has hm (by trop only [S.good,L.x_mod])
    rw [ff,mul_zero,add_zero,div_mul_cancel₀ _ S.s.a_pos.ne']; exact AlmostLE.refl _
  · refine (L.roll_leak t U S.s.lt.le le_rfl).symm.le.trans ?_
    refine AlmostLE.of_le (mul_le_mul_of_nonneg_left (Sub.leak_anti_right _ ?_) S.D.mult_pos.le)
    apply z.powY_range_le S.live L.has hm (by trop only [S.good,L.x_mod])
    rw [ff,mul_zero,sub_zero,div_mul_cancel₀ _ S.s.b_pos.ne']; exact AlmostLE.refl _

/-- Modified width bundle. -/
def inset (t : ℝˢ) (f : S.V.Aut) : S.D.Label S.V :=
  ⟨_, S.k.slot S.s t L.patch, f⟩

theorem belt (t) (f : S.V.Aut) :
    ({ S.arc t with frame := f }).Belt (L.inset t f) L.bill S.k.roof.r L.p :=
  ⟨L.bill_nn,L.bill_mod,rfl,L.i,L.shrink _,L.away,L.thin_fee _⟩

end Loan

theorem enough : Label.Enough S.D S.k.roof.r :=
  ⟨S.D.r_limit,S.D.mult_good.2.1⟩

end Stage
end OAI.NumberTheory.RankCircuits.MW
