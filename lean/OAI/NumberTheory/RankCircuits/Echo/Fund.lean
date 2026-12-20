/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Resonance
public import OAI.NumberTheory.RankCircuits.Echo.Neutral
public import OAI.NumberTheory.RankCircuits.SQ.Metric

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
set_option synthInstance.maxSize 4096


variable {z : Station} {k : Setup z}

/-- Arc fund, backed by a single hot bar flag. -/
structure Fund (k : Setup z) (m : Scale) (p : HPrime) (w : ℝˢ) (Z : k.space.Flag) where
  I : (fieldOf z p w 1).Flag
  range : m < k.g
  screen : Screen z p w 1
  small : m.Mod p.num
  width : 0 < w ∧ m.Mod w ∧ m.Mod w⁻¹
  flags : Z.Fits m
  fits : I.Fits m
  backs : k.Illuminates p w Z I
  can {s} : s.Good k.f → ∃ V, k.Portrait s Z V ∧ k.Receives s Z V ∧ V.Fits m

namespace Fund

variable {m : Scale} {p : HPrime} {w : ℝˢ} {Z : k.space.Flag} (f : k.Fund m p w Z)

local notation "pane" a:arg b:arg => Aperture.mk p a b w 1

def image (a b : ℝˢ) : ((pane a b).chamber z).Flag :=
  ((pane a b).viewer_surj z).push f.I

/-- Charge paid to the arc. -/
def grant (a b : ℝˢ) : z.G.R :=
  (((pane a b).chamber z).dim * Z.ntr - (f.image a b).tr) / z.G.res w

def balance := Z.ntr - f.I.tr / z.G.res w

@[legal] theorem legal_image : Legal f.image := by unfold image; legal
@[legal] theorem legal_grant : Legal f.grant := by unfold grant; legal


variable {a b x : ℝˢ}

include f

theorem pos : 0 < z.G.res w := by xrtrop only [f.range,f.width]

theorem cut_image (t) : ((f.image a b).cut t).dim =
    ((focus z p w 1 a b).image (f.I.cut t)).dim := by
  rw [image, (viewer_surj z (pane a b)).cut_push, viewer_dim]

theorem full (ha : 0 < a) : f.grant a (a*p.num) = f.balance := by
  have e : (f.image a (a*p.num)).tr = f.I.tr := by
    unfold image
    layer t
    rw [← (viewer_surj z (pane a (a*p.num))).push_zero,(viewer_surj z (pane a (a*p.num))).cut_push,(viewer_surj z (pane a (a*p.num))).cut_push,
      viewer_dim,viewer_dim]
    dsimp only
    rw [f.screen.focus_full ha,Screen.image_id,Screen.image_id]
  rw [grant,balance,e,f.screen.chamber_dim (Shell.full p ha), Shell.fraction_full p ha,
    mul_one,one_mul,sub_div, mul_div_cancel_left₀ _ f.pos.ne']

theorem grows (s : Shell p a b) (ax : a ≤ x) (xb : x ≤ b) :
    f.grant a x + f.grant x b ≤ f.grant a b := by
  unfold grant
  rw [f.screen.chamber_dim_step s ax xb, add_mul, ←add_div,
    sub_add_sub_comm, div_le_div_iff_of_pos_right f.pos, sub_le_sub_iff_left]
  layer t
  rw [Flag.cut_zero,Flag.cut_zero,Flag.cut_zero]
  rw [cut_image,cut_image,cut_image]
  split
  · rw [Sub.dim_top,Sub.dim_top,Sub.dim_top,f.screen.chamber_dim_step s ax xb,
      sub_add_sub_comm,sub_le_sub_iff_right]
    exact f.screen.dim_image_step s ax xb _
  · simpa using f.screen.dim_image_step s ax xb _


theorem image_fits (a b) : (f.image a b).Fits m :=
  f.fits.map (viewer_surj z (pane a b)).cutMap

theorem tiny (s : Shell p a b) (t : m.Tiny (fraction p a b)) :
    f.grant a b =ₐ[z.G.res m.v] 0 := by
  let V := (pane a b).chamber z
  have d : m.Tiny V.dim.val := by
    rw [show V.dim = _ from f.screen.chamber_dim s]
    xrtrop only [f.width,f.range,t]
  have v : m.Tiny V.volumeUnit.val := by
    rw [Obj.volumeUnit]
    xrtrop only [d,f.range]
  have e : (f.image a b).tr = (f.image a b).ntr * V.volumeUnit := by
    rw [Flag.ntr_eq, div_mul_cancel₀ _ V.volumeUnit_pos.ne']
  rw [grant,e]
  change (V.dim * _ - _) / _ =ₐ[_] _
  xrtrop only [d,v,f.flags.ntr,(f.image_fits a b).ntr,f.width,f.range]


/-- The fund image precedes every receiving flag, after depth trimming. -/
theorem lights {h} (u : (pane a b).CanTrim z w h)
    {s V} (t : (Aperture.mk p a b w h).Fits z s) (v : V.Fits m) (l : k.Receives s Z V) :
    (u.trim_surj.push (f.image a b)).over ((Aperture.mk p a b w h).φ z s V)
      =ₐ[z.G.res m.v] 0 := by
  have g := f.range
  have dh : (Aperture.mk p a b w h).depth z ≤ barLength z 1 := u.depth
  have eq : ((pane a b).trim z w h).comp ((pane a b).viewer z)
      = t.ok.panelBar dh := by
    apply cancel_epi (toBar_surjective ..)
    rw [Hom.comp_assoc,viewer_toBar,u.trim_depth_panel]
    exact (t.ok.panelBar_toBar dh).symm
  layer c
  by_cases q : m.Mod c
  · right
    rw [u.trim_surj.cut_push,image,(viewer_surj z (pane a b)).cut_push,
      ←Hom.image_comp,eq,t.cut_φ]
    xrtrop only [q,g,(f.backs l t dh c).tiny]
  · left
    have i : (u.trim_surj.push (f.image a b)).Fits m := (f.image_fits a b).map _
    rw [i.far q,(t.φFits v).far q,Sub.leak_self]


theorem leads {s V}
    (t : (pane a b).Fits z s) (v : V.Fits m) (l : k.Receives s Z V) :
    (f.image a b).over ((pane a b).φ z s V) =ₐ[z.G.res m.v] 0 := by
  have u : (pane a b).CanTrim z w 1 := ⟨t.ok,by dsimp only; trop only [f.width]⟩
  have e : u.trim_surj.push (f.image a b) = f.image a b := by
    ext1 c
    rw [u.trim_surj.cut_push,t.ok.trim_self,Screen.image_id]
  exact e ▸ (f.lights u t v l)

end Fund
end OAI.NumberTheory.RankCircuits.SQ.Setup
