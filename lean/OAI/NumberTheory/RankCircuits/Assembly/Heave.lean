/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Zephyr

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

open Param St Filter Real

section
omit [PlaceAPI]

namespace Bench
variable {g : Scale} {A : Arena g} {V : A.Obj} {F : Type*} {B : Bench V F}
    {X : V.Pt} {k L : ℝ}

lemma ray_reach (hk : 0 < k) (hL : 0 ≤ L)
    (ray : ∀ t : ℝ, 0 < t → ∃ Y : V.Pt, Capped (X.d Y) (√k*t) ∧
      B.Moreau Y (L/(2*t)) (L*(1+k*t/2)))
    {D H} (f : B.Reach X D H) :
    L ≤ H + L*√k*D := by
  have u : ∀ᶠ t : ℝ in atTop, L ≤ H + L*√k*D + (L*D^2/2)/t := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    obtain ⟨Y,d,m⟩ := ray t ht
    have e := m.lower (by positivity) (f.trans d)
    field_simp at e ⊢
    linear_combination e + L*t^2*Real.sq_sqrt hk.le
  have := ge_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)) u
  simpa

lemma Floor.ray {y : g.R} (hk : 0 < k) (nn : 0 ≤ y) (st : HasSt y L) (r : B.Floor)
    (ray : L ≠ 0 → ∀ t : ℝ, 0 < t → ∃ Y : V.Pt, Capped (X.d Y) (√k*t) ∧
      B.Moreau Y (L/(2*t)) (L*(1+k*t/2)))
    {f} (h : B.test f) :
    y ≤ₐ[2] B.cost f + y * g.ofReal (√k) * (B.pt f).d X := by
  have n := r f h
  have p : 0 < g.ofReal (√k) := (St.cast_lt ..).mpr (by positivity)
  have l : 0 ≤ L := by shadow_part g.R [st]; trop
  by_cases hz : L = 0
  · subst L; have : y ≺ 1 := by simpa [HasSt, AlmostEq, EmbedStd.zero] using st
    trop
  by_contra e
  shadow_part g.R [st] at hz
  have s := has_sts (by trop : (B.pt f).d X ≼ 1)
  have v := has_sts (by trop : B.cost f ≼ 1)
  have t := ray_reach hk l (ray (by shadow_part g.R [st]; exact hz))
    (Reach.of_test h (.st s) (.st v))
  shadow_part g.R [st,s,v] at t
  exact e t

end Bench

end

namespace Cab
variable {F : Cab z}

local notation "G" => z.main.G
local notation "r" => z.rankR
local notation "ν" => z.main.G.res boot.nu

lemma owned_d (j : ℤˢ) (p q : Param) (e : p.θ = q.θ) :
    HasSt ((F.owned boot j p).d (F.owned boot j q)) (ρ r p q) := by
  have h := F.sky_diag (s:=boot) (by trop only [boot_good]) p q e
  rw [F.sky_eq,F.sky_eq,e,Arena.Obj.Iso.d] at h
  rw [owned,owned,Flag.smul_eq,Flag.smul_eq,← view_unitPt,← view_unitPt,Arena.Obj.Iso.d]
  exact h

omit [PlaceAPI] in
def rate (z : Archive) (p : Param) := z.rankR * exp (p.v + p.c)

omit [PlaceAPI] in
lemma rate_pos (z : Archive) (p : Param) : 0 < rate z p :=
  mul_pos z.rankR_pos (exp_pos _)

variable [SQ.Passage] [SQ.PassagePlus]

lemma Lit.boot_scalar (rays : F.Lit) (p : Param) (e : p.θ = 0)
    {j : ℤˢ} (h : phase 1 j ≼ 1) :
    let y := (G).ofReal (rate z p) * ((G).res (phase 1 j))^2
    (∃ Y : ℝ, HasSt y Y ∧
      (voucher z boot ν couponCap).Recovery (F.owned boot j p) Y) ∧
    (∀ F', (voucher z boot ν testCap).test F' →
      y ≤ₐ[2] (voucher z boot ν testCap).cost F' +
        y * (G).ofReal (√(b r)) * F'.unitPt.d (F.owned boot j p)) := by
  intro y
  let q := p.shear (sts (phase 1 j))
  have s : HasSt (phase 1 j) q.θ := by
    simpa [q,shear,e] using has_sts h
  have eq : F.owned boot j q = F.owned boot j p := by
    rw [owned,owned,show std q = HParam.shear (std p) (std (sts (phase 1 j))) by standardize; rfl,
      F.lamp_shear]
  have t : HasSt ((G).res (phase 1 j)) q.θ := by rtrop only [s]
  have u : HasSt y (L r q) := by
    rw [show L r q = rate z p * q.θ^2 by unfold L rate; simp [q,shear]; ring]
    exact (HasSt.ofReal _ _).mul (t.pow 2)
  rw [← eq]
  have a := CalSlot.boot' (z:=z)
  have c := rays.coupons.boot' (a.rent F rays.lease)
  refine ⟨⟨_,u, by simpa using c.recover q j s⟩, fun F' hf => ?_⟩
  have hp := b_pos z.rankR_pos
  refine Bench.Floor.ray hp (mul_nonneg ((St.cast_lt ..).mpr (rate_pos ..)).le (sq_nonneg _)) u
    (a.floor (by trop only) (by trop only)) ?_ hf
  intro l x hx
  have hz : q.θ ≠ 0 := fun w => l (by simp [L,w])
  refine ⟨_,Capped.st ?_,c.ray q hz j s x hx⟩
  have st := owned_d (F:=F) j q (step r q x) rfl
  rwa [ρ,dsq_step z.rankR_pos,sqrt_mul hp.le,sqrt_sq hx.le] at st
