/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Shutters

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

namespace Stage

variable (S : Stage F ξ ε r)
  {a b : Slot} {i j : ℤ} {w h : ℝˢ}

variable (W : Size w ε) (H : Size h ε)

abbrev shift := (S.rectM W H).deck.depth

private lemma stable_origin {e : ℕˢ} (m : gS.Mod (z.main.fare r.p e)) (t) :
    (S.shift W H e).image ((S.rectM W H).flag.cut t) ⊆ₐ[gS]
      (S.rectM W H).flag.cut t := by
  obtain ⟨a,ha,f,_⟩ := S.fitting W H 0
  let U := (S.cold a).cut t
  let V := (z.main.ver a (z.main.powMat r.p e)).image U
  have scalar : z.main.Stable a gS U := by
    rw [show U = _ from S.cut_cold a t]
    exact (S.dawn.stable (VF.good_pin (S.sound ha)) _).weaken (by trop)
  have le : V ⊆ₐ[gS] U := scalar.scalar.pow m
  have proj :
      (r.pane w h).φCut z.main a V ⊆ₐ[gS] (r.pane w h).φCut z.main a U := by
    rw [Sub.leAt_eye]
    have p := f.φCut_leak V U
    rw [f.ok.depth] at p
    change _ ≤ z.main.G.res h * _ at p
    rtrop only [p,H,S.e,le.tiny,Sub.leak_nonneg ((r.pane w h).φCut z.main a V) ((r.pane w h).φCut z.main a U)]
  have wire := S.shutter W H ha f
  refine (eye_image _ (wire.cut t).2).trans (LeAt.trans ?_ (wire.cut t).1)
  unfold shift
  rw [← Hom.image_comp, ← wire.link.depth, Hom.image_comp,S.root_depth,S.root_cut]
  exact (LeAt.of_le (Hom.image_mono _
    ((z.main.vlModel (S.live ha) S.has z.main.valid_canon).power
       (m.mono (by trop)) U))).trans proj


lemma stable_shift {e : ℕˢ} (m : gS.Mod (z.main.fare r.p e)) (k t) :
    (S.shift W H e).image ((S.rect W H).sub k t) ⊆ₐ[gS] (S.rect W H).sub k t := by
  dsimp only [Body.sub,rect,Machine.body]
  rw [Machine.run_cut,← Hom.image_comp,
      (S.across_act ((S.rectM W H).deck.link_depth e) k).eq, Hom.image_comp]
  exact eye_image _ (S.stable_origin W H m t)

variable {u v : ℝˢ} {e k : ℕˢ}

lemma shift_range (U : Size u ε) (uw : u ≤ w)
    (bill : u =ₐ[z.main.sharp.v] z.main.fare r.p e) :
    (S.shift W H e).range = ((r.pane w h).trim z.main u h).ker := by
  obtain ⟨a,ha,f,_⟩ := S.fitting W H 0
  have trim := S.trimmer W H U H uw le_rfl
  have g : (r.pane u h).Fits z.main a := trim.crop_fits f
  rw [← f.shutter_surj.image_preimage ((r.pane w h).trim z.main u h).ker,
      ← Hom.preimage_bot, ← Hom.preimage_comp, trim.trim_shutter f, Hom.preimage_bot,
      S.shutter_ker ha g bill, Hom.image_sup, Hom.image_rollIm,
      ← Hom.image_top ((S.root ha).deck.depth e),← Hom.image_comp,
      (S.shutter_link W H ha f).depth, Hom.image_comp, Hom.image_top, f.shutter_surj.range,
      Hom.image_top, Sub.roll_top, (S.rect_block W H).free.kill,sup_bot_eq]


lemma shift_zero (bill : w =ₐ[z.main.sharp.v] z.main.fare r.p e) :
    S.shift W H e = 0 := by
  ext x
  have p := (S.shift W H e).apply_mem_range x
  rw [S.shift_range W H W le_rfl bill,(S.ok W H).trim_self,Hom.mem_ker,Hom.id_apply] at p
  rw [p,Hom.zero_apply]

omit [PlaceAPI] in
private lemma tail_eq {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj}
    {f : X ⟶ₕ Y} {g : X ⟶ₕ Z} {a b : X.End}
    (p : f.Surjective) (q : g.Surjective) (r : a.range = f.ker) (s : b.range = g.ker)
    (e : a * b = 0) (dim : X.dim = Y.dim + Z.dim) :
    a.ker = g.ker := by
  symm
  apply Sub.eq_of_le_of_dim_ge
  · rw [← s]
    intro _ _ h
    obtain ⟨x,rfl⟩ := Hom.mem_range.mp h
    rw [Hom.mem_ker,← Hom.mul_apply,e,Hom.zero_apply]
  · have c := f.dim_ker_add_range
    have d := g.dim_ker_add_range
    rw [p.range,Sub.dim_top,← r] at c
    rw [q.range,Sub.dim_top] at d
    linarith [a.dim_ker_add_range]


lemma vertical (U : Size u ε) (V : Size v ε) (sum : w = u + v) :
    Split (S.rect W H) (S.rect U H) (S.rect V H) ((r.pane w h).trim z.main u h) := by
  have a : u ≤ w := by trop
  have b : v ≤ w := by trop
  have areas : S.area w h = S.area u h + S.area v h := by
    rw [sum,area,S.rate_add U V,mul_add]; rfl
  have T := S.trim W H U H a le_rfl
  have R := S.trim W H V H b le_rfl
  let e := z.main.step r.p u
  let k := z.main.step r.p v
  have l : u =ₐ[z.main.sharp.v] z.main.fare r.p e := (S.ok U H).step
  have m : v =ₐ[z.main.sharp.v] z.main.fare r.p k := (S.ok V H).step
  have zero : S.shift W H e * S.shift W H k = 0 := by
    rw [← Deck.depth_add]
    apply S.shift_zero
    push_cast
    rw [sum,z.main.fare_add]
    exact l.add m
  have head := S.shift_range W H U a l
  have tail := tail_eq T.epi R.epi head (S.shift_range W H V b m) zero (by
    rw [(S.rect_block W H).dim, (S.rect_block U H).dim, (S.rect_block V H).dim, areas])
  exact (Shifter.ofEnd _ head.le tail).split T R (S.stable_shift W H (by trop only [l,U,S.e]))
    (S.length_split W H U H V H areas)


lemma rooted : F.Rooted (S.rectM W H).deck (S.rect W H).base := by
  obtain ⟨a,ha,f,_⟩ := S.fitting W H 0
  have L := S.shutter W H ha f
  let e := z.main.step r.p w
  have bill : w =ₐ[z.main.sharp.v] z.main.fare r.p e := (S.ok W H).step
  have y : Size (z.main.fare r.p e) ε := by trop only [W,bill,S.e]
  refine ⟨a,S.land ha,e,_,L.epi,_,S.mod,y₀,S.sound ha,by trop only [r.log],?_,?_,
    by trop only [y,S.e],?_,S.shift_zero W H bill,Span.base_NS,by trop only [S.e],?_⟩
  · have k : (S.root ha).deck = (S.land ha).deck := by
      dsimp only [root]
      rw [show std (0:ℤ) = 0 by standardize; rfl,Deck.retag_zero]
    rw [← k]
    exact L.link
  · have cast : ((e : ℤˢ) : ℝˢ) = e := by push_cast; rfl
    have : (e : ℝˢ) ≤ Pas.volLong := by trop only [y,r.log,S.e,cast,Pas.volLong_real]
    exact_mod_cast this
  · rw [(S.rect_block W H).dim]
    unfold area rate
    rtrop only [y,W,H,S.sector ha,S.e,S.xi,S.mat]
  · convert L.near (S.rect_block W H).sized using 2
    · rfl
    ext1
    rw [Flag.cut_scale (inv_pos.mpr S.e.1), Hom.Surjective.cut_push,Hom.Surjective.cut_push,
        S.root_cut,S.cut_cold,z.main.cut_dyHome _ S.has]

    rfl
