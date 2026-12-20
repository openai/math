/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Vertical
public import OAI.NumberTheory.RankCircuits.Por.Diamond

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

omit [PlaceAPI] in
lemma Grove.Tag.le {i} {a b} (ha : r.Tag ε i a) (hb : r.Tag ε i b)
    (l : a.t ≤ b.t) : a ≤ b := by
  rw [Slot.le_def,ha.same hb,HB.subset]
  exact ⟨⟨le_rfl,le_rfl⟩,l⟩

namespace Stage

variable (S : Stage F ξ ε r)
  {a b : Slot} {i j : ℤ} {w h : ℝˢ}

variable (W : Size w ε) (H : Size h ε)

lemma overtake (ha : r.Tag ε i a) (hb : r.Tag ε i b)
    (ab : a ≤ b) (f : (r.pane w h).Fits z.main b)
    (wide : a.t*r.p.log + h*a.b ≤ w) :
    ∃ u, Bridge (S.rect W H) (S.bar ha H) u ∧
      u.comp ((r.pane w h).shutter z.main b) =
        (r.into z.main a h).comp (z.main.resY b a r.p .canon) := by
  let j := z.main.resY b a r.p .canon
  let g := (r.into z.main a h).comp j
  let e := z.main.step r.p w
  have bill : w =ₐ[z.main.sharp.v] z.main.fare r.p e := f.ok.step
  have y : h*a.b ≤ₐ[z.main.sharp.v] z.main.fare r.p e - a.t*r.p.log*Mode.canon.flag := by
    have : Mode.canon.flag ≤ 1 := by unfold Mode.flag; split <;> norm_num
    have := mul_le_of_le_one_right (show 0 ≤ a.t*r.p.log by trop only [ha,r.log]) this
    trop only [this,bill,wide]


  have d : (z.main.powY a r.p .canon e).range ≤
      (r.full z.main a).rollIm (z.main.G.res h) :=
    z.main.powY_range_le (S.live ha) S.has z.main.valid_canon (S.mod_size H) y
  have link : (S.root hb).deck.Link (S.root ha).deck j :=
    ((S.land hb).link_res ab (S.land ha)).retag _
  have k : ((r.pane w h).shutter z.main b).ker ≤ g.ker := by
    unfold g
    rw [S.shutter_ker hb f bill,← Hom.preimage_bot,Hom.preimage_comp,
        Hom.preimage_bot,toBar_ker,← Hom.image_le,Hom.image_sup]
    refine sup_le ?_ ?_
    · rw [← Hom.image_top, ← Hom.image_comp,link.depth,Hom.image_comp,S.root_depth]
      exact (Hom.image_le_range ..).trans d
    · rw [Hom.image_rollIm]; exact Sub.roll_le_rollIm ..
  let u := Hom.epiDesc _ g f.shutter_surj k
  have eq : u.comp ((r.pane w h).shutter z.main b) = g := by
    ext; rw [Hom.comp_apply]; exact Hom.epiDesc_spec ..
  refine ⟨u,?_,eq⟩
  unfold rect bar
  apply Wire.bridge
  apply (S.shutter W H hb f).cancel
  rw [eq]
  exact S.res_wire hb ha ab H (S.bar_block ha H).free.kill (S.inlet ha h)


set_option linter.unusedSectionVars false in
include S H in
lemma chase_fit (ha : r.Tag ε i a) (hb : r.Tag ε i b)
    (f : (r.pane w h).Fits z.main b) (wide : a.t*r.p.log + h*a.b ≤ w) : a ≤ b := by
  have l : w + h*b.b ≤ b.t*r.p.log := f.2.2.2
  apply ha.le hb
  exact le_of_mul_le_mul_right (by trop only [l,wide,H]) r.log.1

lemma over_bar (ha : r.Tag ε i a) (wide : a.t*r.p.log + h*a.b ≤ w) :
    ∃ u, Bridge (S.rect W H) (S.bar ha H) u := by
  obtain ⟨_,hb,f,_⟩ := S.fitting W H i
  obtain ⟨u,v,_⟩ := S.overtake W H ha hb (S.chase_fit H ha hb f wide) f wide
  exact ⟨u,v⟩

lemma diamond_rect (ha : r.Tag ε i a)
    {d t u v} (D : Size d ε) (T : Size t ε) (U : Size u ε) (V : Size v ε)
    (width : w = u + v) (depth : h = d + t)
    (wide : a.t*r.p.log + h*a.b ≤ w)
    (wide' : a.t*r.p.log + d*a.b ≤ u) (k) :
    (S.bar ha H).energy k - (S.bar ha T).energy k
      ≤ₐ[S.board.prec] (S.rect W H).energy k - (S.rect V H).energy k - (S.rect U T).energy k := by
  obtain ⟨_,hb,f,_⟩ := S.fitting W H i
  have ab := S.chase_fit H ha hb f wide
  obtain ⟨q,b,e⟩ := S.overtake W H ha hb ab f wide


  have x := S.trimmer W H U H (by trop only [V,width]) le_rfl
  have y := S.trimmer U H U D le_rfl (by trop only [T,depth])
  obtain ⟨q',_,e'⟩ := S.overtake U D ha hb ab (y.crop_fits (x.crop_fits f)) wide'
  have le : z.main.G.res d ≤ z.main.G.res h := by
    rw [depth,Scale.res_add (S.mod_size D) (S.mod_size T)]
    exact le_add_of_nonneg_right (S.pos T).le
  refine diamond (S.vertical W H U V width)
    (S.horizontal U H D T depth).rebate b
    (S.bar_split ha H D T le depth).rebate ?_ k
  have eq : ((r.full z.main a).barCut le).comp q =
      q'.comp (((r.pane u h).trim z.main u d).comp ((r.pane w h).trim z.main u h)) := by
    apply Pas.right_epi f.shutter_surj
    rw [Hom.comp_assoc,e,Hom.comp_assoc q',Hom.comp_assoc,x.trim_shutter f,
        y.trim_shutter (x.crop_fits f),e']
    ext; rw [Hom.comp_apply,Hom.comp_apply,Hom.comp_apply]; exact barCut_toBar ..
  rw [eq]
  intro _ _ m
  rw [Hom.mem_ker,Hom.comp_apply,Hom.mem_ker.mp m,Hom.apply_zero]
