/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Strut

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

open ScaleSeq St SQ Collision Prism
variable {ε : ℝˢ} (d : Recipe) (q : Strip)
local notation "s" => q.slot ε
local notation "e" => z.main.G.res ε

namespace Cab

variable (F : Cab z) (r : Strut ε)

local notation "U" => F.brace d q ε
local notation "J" => F.ghost d q ε none

include r

lemma brace_comm :
    Commute (F.glide s ε) (J) ∧ Commute (F.glide s ε) (U) := by
  have hs : z.main.Live s := by trop only [r.1.site q]
  have t := F.torch.trio hs
  have h := q.grain_kindling d r
  have k := F.word_load d q 0 ε r.1.eps
  have f : Pas.hpFree F.air.home (F.word d q 0 ε) := by
    rw [word_eq]
    exact (F.air.orth_mix_wing _ _).symm.get.map _
  have b : Pas.Ready F.air.home (Pas.tickMany (iconst _ ε)) :=
    .tick Pas.vol_volLong (.const ..) (fun _ => by rw [iconst_apply]; trop only [r])
  exact ⟨t.mast.move_fire t.gun_mast b k f,(F.torch.tuned_girder hs h).move_fire
    (F.torch.girder_gun hs h).symm b k f⟩

omit r
def cushionVal (z : Archive) (p : Param) :=
  std (coarseK z.E) * (HParam.dome z.E (std p)).swap.charge

def cushion (G : Gear z.rankR) :=
  max 1 (max (sts (cushionVal z (G.east 0)) + 1) (sts (cushionVal z (Param.y 0)) + 1))


omit [PlaceAPI] in
lemma one_cushion (G : Gear z.rankR) : 1 ≤ cushion G := le_max_left ..

omit [PlaceAPI] in
lemma cushion_bound (p : Param) (K) (h : sts (cushionVal z p) + 1 ≤ K) :
    cushionVal z p ≼ 1 ∧ cushionVal z p ≤ std K := by
  have i := charge_rate (HParam.ns_dome z.E (ns_std p)).pan_swap
  have m : cushionVal z p ≼ 1 := by unfold cushionVal; trop only [i]
  have a := std_strictMono.monotone h
  rw [std_add,std_one] at a
  exact ⟨m,by trop only [has_sts m,a]⟩

include r

lemma brace_distance (p : Param) (K) (h : sts (cushionVal z p) + 1 ≤ K) :
    Capped (((U) • F.lamp s (std p)).nd₁ ((J) • F.lamp s (std p))/e)
      (K*d.η / Real.sqrt q.s) := by
  have i := cushion_bound p K h
  let δ := ε * std (q.grain d)
  have j : Kindling δ := q.grain_kindling d r
  have m : z.main.G.Mod (cushionVal z p * δ) := by trop only [i,j]
  rw [Flag.nd₁_comm,mul_div_assoc,← Strip.grain]
  refine normalize_limit (k:=Q 1000000) (by trop only) r.1.1 (by trop only [r])
    (by trop only [r]) ?_
  rw [std_mul,mul_right_comm,mul_assoc]

  let x := ((J) • F.lamp s (std p)).nd₁ ((U) • F.lamp s (std p))
  have k : x ≤ₐ[z.main.G.res (Q 1000000)] z.main.G.res (cushionVal z p * δ) :=
    F.girder_nd₁ (by trop only [r.1.site q]) j (ns_std p) (F.word_load d q 0 ε r.1.eps)
  refine AlmostLE.trans (show x.val ≤ₐ[_] cushionVal z p * δ by rtrop only [m,k])
    (.of_le (mul_le_mul_of_nonneg_right i.2 (by trop only [j])))


omit r [PlaceAPI] in
private lemma slide_off {H : Scale} {κC : HX.Sig H} {C : HX H κC} {W : C.Obj}
    (u v : W.Aut) (A B : W.Flag) {w : H.R} (p : 0 < w) (n : A.nd B ≺ w) :
    (u.move A).nd₁ (v.move A)/w ≤ₐ[2] (u.move B).nd₁ (v.move B)/w := by
  have t := div_le_div_of_nonneg_right
    (((u.move A).nd₁_triangle (u.move B) (v.move A)).trans
      (add_le_add le_rfl ((u.move B).nd₁_triangle (v.move B) (v.move A)))) p.le
  rw [u.nd₁_move,v.nd₁_move,B.nd₁_comm A,add_div,add_div] at t
  trop -triggers only [t,p,n,A.nd₁_le_nd B,A.nd₁_nonneg B]

variable (G : Gear z.rankR)
local notation "Y" => F.land (Slot.mu (q.slot ε)) (Param.y 0)
local notation "S" => F.move (q.slot ε) ε (std (G.east 0))

lemma brace_y :
    Capped (((U).move (Y)).nd₁ ((J).move (Y))/e) (cushion G * d.η / Real.sqrt q.s) := by
  apply (brace_distance d q F r (Param.y 0) (cushion G)
    ((le_max_right ..).trans (le_max_right ..))).down
  refine slide_off _ _ _ _ (by rtrop only [r]) ?_
  rtrop only [r,F.land_lamp («s»:=s) (by trop only [r.1.site q]) (Param.y 0)]


lemma brace_s :
    Capped (((U).move (S)).nd₁ ((J).move (S))/e) (cushion G * d.η / Real.sqrt q.s) := by
  have c := brace_comm d q F r
  change Capped (((U) • (S)).nd₁ ((J) • (S))/_) _
  rw [move, ← mul_smul, ←c.2.eq]
  rw [← mul_smul (J) _ _, ←c.1.eq,mul_smul,mul_smul]
  change Capped (((F.glide s ε).move _).nd₁ ((F.glide s ε).move _)/_) _
  rw [Iso.nd₁_move]
  exact brace_distance d q F r _ _ ((le_max_left ..).trans (le_max_right ..))
