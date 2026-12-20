/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Binder
public import OAI.NumberTheory.RankCircuits.Assembly.Shears
public import OAI.NumberTheory.RankCircuits.Assembly.Gain

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open SQ Eng St Param Filter Collision ScaleSeq

lemma boot_anchor : Anchor z.torque deskScale boot where
  good := by trop only [boot_good]
  thin := by trop only [boot_spec,boot_small]
  deep := boot_small.2.2
  cheap := by unfold Fixture.tax; trop only [boot_small,z.torque.K_bounds]

namespace Cab

variable {F : Cab z} {k : Steps z} {ε : ℝˢ} {w : ℝ}

local notation "X(" G ")" => x z.rankR (Gear.m G) 0

section
omit [PlaceAPI]

lemma marker_rate (G : Gear z.rankR) :
    G.m * (rate z X(G) - rate z (y 0)) = G.charge := by
  unfold Gear.charge rate
  simp only [x,y,zero_add,Real.exp_zero]
  ring

lemma marker_fee (G : Gear z.rankR) (h : Postmarked k ε w) :
    std G.m * ((postage z X(G) k).val - (postage z (y 0) k).val) ≤ₐ[deskScale.v]
      std (G.charge*w) * ε^2 + ε^3 := by
  let ι := z.main.G.ofReal
  have t : ι G.m * ((postage z X(G) k) - (postage z (y 0) k)) ≤
        ι (G.charge*w) * (z.main.G.res ε)^2 := by
    unfold ι postage
    rw [cast_mul,←sub_mul,←mul_assoc,←cast_sub,←cast_mul,marker_rate,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.ave_le ((cast_le ..).mpr (G.charge_nonneg z.rankR_pos))
  unfold ι at t
  rw [← Scale.res_std (x:=G.charge*w),
      ← Scale.res_pow (by trop only [h.eps]),
      ← Scale.res_mul (by trop only) (by trop only [h.eps])] at t
  rtrop only [t,h.eps]

end

/-- Vertical prices available, before design. -/
def Freight (F : Cab z) (G : Gear z.rankR) (ε : ℝˢ) : Prop :=
  ∀ (k : Steps z) (w : ℝ), Postmarked k ε w →
    AnchorPay z.torque deskScale ε (std G.m) (std (G.charge*w)) boot
      (F.spine X(G) k) (F.spine (y 0) k)

theorem Lit.freight [Passage] [PassagePlus] (r : F.Lit) (G : Gear z.rankR) :
    ∀ᶠ ε in Slow, F.Freight G ε := by
  have hi := r.ladder X(G) rfl
  have lo := r.ladder (y 0) rfl
  filter_upwards [hi,lo] with ε ex why
  intro k w h
  have m (p) : deskScale.Mod (postage z p k).val := by rtrop only [h.bdd p]
  refine ⟨by trop only, _, _, m X(G), m (y 0), marker_fee G h,
    ex.recover h, why.recover h, ?_⟩
  obtain ⟨C,p,c,f⟩ := why.floor h
  refine ⟨C,p,c,fun A b => ?_⟩
  have hy : (F.spine (y 0) k).box amplitude :=
    (F.lamp_box boot (ns_std (y 0))).move _
  obtain ⟨Z,u,t,n⟩ := (CalSlot.boot' (z:=z)).prune (k:=amplitude)
    (by trop only) (by trop only) (by trop only) b
  refine (f Z (u.mono (by trop only))).trans ((t.add (AlmostLE.of_le ?_)).add (AlmostLE.of_le le_rfl))
  exact mul_le_mul_of_nonneg_left (n _ hy) (mul_nonneg p (sq_nonneg _))
