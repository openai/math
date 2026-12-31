module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Pool.Curtain
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelCrop

/-!
# Accounting and distance comparison under pooling
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


variable {A : Alphabet}

/-- The literal flag is very close to a safe one, at the stated fee rate and size.
This lets us use unbounded activation, with surrogate at the depth clipping radius. -/
def Warm (s : Side) (R D : ℝ) (x : (F.slot (f.X s b)).Flag A) : Prop :=
  ∃ y, Safe (F.fee (f.X s b)) (b.vol s * c.rate b R) D y ∧ dist x y ≤ D^2/c.depth

namespace Warm

variable {R D E : ℝ} {x y : (F.slot (f.X s b)).Flag A}

lemma mono (h : Warm s R D x) (he : D ≤ E) : Warm s R E x := by
  obtain ⟨_,hs,hd⟩ := h
  exact ⟨_,hs.mono he, by tropical [he,hd,hs.one,c.depth_pos]⟩

lemma of_safe (h : Safe (F.fee _) (b.vol s * c.rate b R) D x) :
    Warm s R D x :=
  ⟨x,h,by rw [dist_self]; exact div_nonneg (sq_nonneg _) c.depth_pos.le⟩

lemma run (h : Warm s R D x) {B} (q : Port A B) :
    Warm s R D ((F.slot _).run q x) :=
  let ⟨_,hs,hd⟩ := h
  ⟨_,hs.run q, by simpa⟩

variable (v : Venue F C f b) (hr : Radius c R)
include v hr
lemma play {x : S.Flag A} (hx : Tail x D) (hD : 1 ≤ D) :
    Warm s R D ((F.slot (f.X s b)).play x) :=
  of_safe (Safe.play (v.slopeR s hr).total_le hD hx)

lemma add (hx : Warm s R D x) (hy : Warm s R E y) :
    Warm s R (100*(D+E)) (x+y) := by
  obtain ⟨_,hs,hd⟩ := hx
  obtain ⟨_,ht,he⟩ := hy
  refine ⟨_,Safe.add (v.slopeR s hr) hs ht, (dist_sum_le ..).trans ?_⟩
  tropical [hs.one,ht.one,hd,he,c.depth_pos]

lemma echo {x : f.Fire s S A} (hx : ∀ i, Tail (x i) D) (hD : 1 ≤ D) :
    Warm s R (100*D) ((F.reduce (f.X s b)).flag (v.echo x)) := by
  refine ⟨_,(v.safe_flare s hx hD).relax (by tropical [v.cash s hr]) le_rfl, ?_⟩
  rw [dist_comm]
  apply ((v.slot.reduction _).dist_le ..).trans
  tropical [v.dist_flare hx,hD,c.depth_pos]

end Warm

variable {R : ℝ} {x y : (F.slot (f.X s b)).Flag A}

/-- Fast proxy at depth. -/
def Wisp (x : (F.slot (f.X s b)).Flag A) (D : ℝ) :=
  ∃ y, y.InRange (-c.depth) c.depth ∧ (F.fee (f.X s b)).toll c.depth y ≤ ↑D ∧
    mist x y ≤ c.z (-9000)

lemma Warm.wisp (v : Venue F C f b) (hr : Radius c R)
    (hx : Warm s R (c.M ^ 500) x) : Wisp x (c.z 20000) := by
  obtain ⟨y,hs,hd⟩ := hx
  refine ⟨_,y.inRange_clip (neg_le_self c.depth_pos.le),
    (hs.toll (v.slopeR s hr) c.depth_pos.le).trans (EReal.coe_le_coe ?_),
    (mist_le_dist ..).trans ((dist_triangle _ y _).trans ?_)⟩
  · tropical unfold [Tempo.depth, Tempo.z] [v.big.stock, v.big.vol_bnd v.fits s,
      v.big.rate_q v.fits hr.pos.le hr.upper]
  · rw [dist_comm y]
    tropical unfold [Tempo.depth, Tempo.z] [hd,hs.tail.tail _ c.depth_pos,v.big.stock]

lemma Wisp.rotate (v : Venue F C f b) (hx : Wisp x (c.z 20000))
    (g : f.Pane s b → Equiv.Perm A) : Wisp ((f.pix s b).rotate g x) (c.z 30000) := by
  obtain ⟨y,hy,ty,my⟩ := hx
  refine ⟨_,(f.pix s b).rotate_inRange v.slot g y hy,
    ((f.pix s b).toll_rotate_le v.slot g y (v.reg v.band _) (v.panes v.band _)
      (neg_le_self c.depth_pos.le) hy).trans ?_,
    ((f.pix s b).d1_rotate v.slot _ _ _).trans_le my⟩
  apply (add_le_add_left ty _).trans
  rw [← EReal.coe_add]
  apply EReal.coe_le_coe
  have he := (v.good.budget s b v.band).2
  rw [c.cost_eq] at he
  have hm : (f.X s b).otherMass ≤ c.z 4 := v.side_mass v.fits s.flip s
  tropical unfold [Tempo.depth, Tempo.z] [he, v.big.vol_bnd v.fits s,
    v.big.rate_P v.fits.width, hm, v.mass v.band s, Tempo.Big.mass_bnd v.fits, v.big.stock]


lemma Wisp.mono {D} (hx : Wisp x D) {E} (he : D ≤ E) : Wisp x E :=
  let ⟨_,hy,ty,my⟩ := hx
  ⟨_,hy,ty.trans (EReal.coe_le_coe he),my⟩

namespace Pool
variable (p : Pool F C f s b)
variable (hx : Wisp x (c.z 1000000)) (hy : Wisp y (c.z 1000000))
include hx hy

lemma defect_wisp :
    p.gap (p.seeL (x+y)) (p.seeL x + p.seeL y) ≤ c.z (-8000) := by
  obtain ⟨u,hu,tu,mu⟩ := hx
  obtain ⟨v,hv,tv,mv⟩ := hy
  apply (p.gap_triangle4 _ (p.seeL (u+v)) (p.seeL u + p.seeL v) _).trans
  rw [p.gap_comm (p.seeL u + p.seeL v) _]
  apply (add_le_add (add_le_add (p.seeL_le ..) (p.gap_defect hu hv tu tv))
    ((p.gap_add ..).trans (add_le_add (p.seeL_le ..) (p.seeL_le ..)))).trans
  tropical unfold [Tempo.z] [mist_add x y u v,mu,mv,p.h.big.stock]

lemma descend_wisp (h : p.gap (p.seeL x) (p.seeL y) ≤ c.z (-4000)) :
    mist x y ≤ c.z (-3000) := by
  obtain ⟨u,hu,tu,mu⟩ := hx
  obtain ⟨v,hv,tv,mv⟩ := hy
  apply (mist_triangle4 _ u v _).trans
  rw [mist_comm v y]
  have hb : c.depth ≤ c.z 1000000 := by tropical unfold [Tempo.depth, Tempo.z] [p.h.big.stock]
  have hd := p.descent c.depth_pos.le hb hu hv tu tv
  rw [← p.gap_seeL] at hd
  have tr := p.gap_triangle4 (p.seeL u) (p.seeL x) (p.seeL y) (p.seeL v)
  rw [p.gap_comm (p.seeL u) (p.seeL x)] at tr
  tropical unfold [Tempo.z] [hd,tr,p.seeL_le x u,p.seeL_le y v,h,mu,mv,p.h.big.stock]

end Pool

lemma Warm.ticket_wisp (v : Venue F C f b) (hr : Radius c R)
    {D : ℝ} (hx : Warm s R D x) (hD : D ≤ c.M^500) :
    Wisp x (c.z 1000000) :=
  ((hx.mono hD).wisp v hr).mono (by tropical unfold [Tempo.z] [v.big.stock])

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
