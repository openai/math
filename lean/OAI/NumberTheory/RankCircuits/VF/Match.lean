/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.DigitEy
public import OAI.NumberTheory.RankCircuits.Pool.Tiny

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

open Tally

section
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {I : NSA.Obj.{0}} [G.Small I] [g.Small I]

lemma eqAt_pi {F : I → C.Obj} (f : Legal F)
    {U V : ∀ i, (F i).Sub} (l : Legal U) (r : Legal V) (h : ∀ i, U i ≡ₐ[g] V i) :
    Sub.pi U ≡ₐ[g] Sub.pi V := by
  have n := g.small_mod I
  constructor
  · rw [Sub.leAt_eye,Sub.leak_pi (U:=U) (V:=V)]
    vfocus_sum
    exact fun i => (h i).1.tiny
  · rw [Sub.leAt_eye,Sub.leak_pi (U:=V) (V:=U)]
    vfocus_sum
    exact fun i => (h i).2.tiny
end

variable [PlaceAPI]
variable {z : Archive} {s t : Slot} {x y : ℝˢ} {p : HPrime} {o : Output z}
variable {L H : Slot}

namespace Dawn
variable (d : Dawn o)
include d

theorem lens_match {k : ℕˢ} (l : L.Good gS) (h : H.Good gS)
    (a : s ≤ L) (b : t ≤ H) (pair : z.main.Pairing s t p k) (u) :
    (z.main.loOn s t L p).image (o.photo p L u) ≡ₐ[gS]
      (z.main.hiOn s t H p).image (o.photo p H u) := by
  have sl := HB.subset.mp ((Slot.le_def ..).mp a).1
  have th := HB.subset.mp ((Slot.le_def ..).mp b).1
  have pk : p.num ≤ p.num ^ k := by
    have r : 1 ≤ p.num := by trop
    have kp := pair.pos
    standardize with kp r
    exact le_self_pow₀ r kp.ne'
  have n : gS.Mod p.num := by trop only [l,h,sl,th,pair.left,pk]
  let depth := (t.t + s.t) * p.log / t.a
  have i : Inspection z p depth :=
    ⟨pair.has,n,by trop +zetaDelta only,
      by trop +zetaDelta only [n,l,h,th,
        ((Slot.le_def ..).mp a).2, ((Slot.le_def ..).mp b).2]⟩
  have ll := live_pin z (good_pin l)
  have lh := live_pin z (good_pin h)
  have kill : (z.main.Lens s t p).rollIm i.r = ⊥ := by
    rw [← Sub.roll_top, ← (z.main.loOn_surj pair ll a).range, ← Hom.image_rollIm]
    exact bot_unique (Hom.image_le.mpr (z.main.le_loOn_ker pair L))
  have plain (U : (z.main.Lens s t p).Sub) : seen i.r U = U := by
    rw [seen, kill, sup_bot_eq]
  have rg : Regular (max (L.t * p.log) (H.t * p.log)) := by
    rcases max_choice (L.t*p.log) (H.t*p.log) with e|e
    · rw [e]; exact i.pay l
    · rw [e]; exact i.pay h
  have el := Seen.congr (z.main.loOn s t L p)
    (d.ey_reel i l rg.sized (.of_le (le_max_left ..)) u)
  have eh := Seen.congr (z.main.hiOn s t H p)
    (d.ey_reel i h rg.sized (.of_le (le_max_right ..)) u)
  rw [plain,plain, ← Hom.image_comp] at el eh
  rw [z.main.lensOn_ey pair ll a lh b (rg.width z)] at el
  exact el.symm.trans eh

theorem joint_match (l : L.Good gS) (h : H.Good gS) (c : z.main.PoolCross L H) (u) :
    z.main.poolLow L H ((o.Y L).cut u) ≡ₐ[gS]
      z.main.poolHigh L H ((o.Y H).cut u) := by
  let : gS.Light (z.main.hits L H) := c.light (by trop only [l,h])
  let : gS.Small (z.main.hitIdx L H) := Scale.light_small ..
  rw [z.main.poolLow_eq,z.main.poolHigh_eq]
  refine eqAt_pi (by legal) (by legal) (by legal) (fun i => ?_)
  exact d.lens_match l h (HitSide.lo.low_sub ..).le (HitSide.lo.high_sub ..).le
    (c.pairing (z.main.mem_hits_ival i)) u

theorem joint_nd₁ (l : L.Good gS) (h : H.Good gS) (c : z.main.PoolCross L H) :
    ((z.main.poolLow L H).map (o.Y L)).nd₁ ((z.main.poolHigh L H).map (o.Y H))
      =ₐ[z.main.G.res gS.v] 0 := by
  rw [Flag.nd₁_eq, c.pool_unit]
  have m : gS.Mod (z.main.pool L H).dim.val⁻¹ := by
    trop only [c.dim_pool_range,l,h]
  have v := edge_v (gS_G z)
  layer u
  simp only [CutMap.cut_map]
  rcases le_or_gt u (-amplitude) with a|a
  · left
    rw [(d.boxY L).low a,(d.boxY H).low a]
    simp
  rcases le_or_gt u amplitude with b|b
  · right
    have e := d.joint_match l h c u
    have s : gS.Mod amplitude := by trop only
    rtrop -triggers only [e.1.tiny,e.2.tiny,m,v,a,b,s]
  left
  rw [(d.boxY L).high b,(d.boxY H).high b]
  simp

end Dawn
end OAI.NumberTheory.RankCircuits.VF
