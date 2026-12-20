module

public import OAI.NumberTheory.RankCircuits.Freeze.Sounding
public import OAI.NumberTheory.RankCircuits.Freeze.DryLand
public import OAI.NumberTheory.RankCircuits.Freeze.Refraction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

set_option linter.unusedSectionVars false

namespace Cruise

/-- Horizontal (true) or vertical (false). -/
def pan (side : Bool) (p : Pano z) := if side then p.swap else p

theorem ns_pan {p : Pano z} (side : Bool) (b : NS p) : NS (pan side p) := by
  unfold pan; split; exact b.pan_swap; exact b

theorem pan_c (p : Pano z) (side : Bool) : (pan side p).c = p.c := by
  unfold pan; split; standardize; rfl; rfl

theorem pan_d (p q : Pano z) (side : Bool) : hdist (pan side p) (pan side q) = hdist p q := by
  unfold pan; split
  · standardize
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [Panel.dist_sq,Panel.dist_sq,Panel.dsq_swap]
  · rfl

variable (R : Cruise z)

def lane (side : Bool) := if side then R.C.row else R.C.tail
def ear (side : Bool) (p : Pano z) := R.bow (pan side p)

/-- Acoustic input. -/
structure Presto : Prop where
  played : ∃ a, R.Valid a ∧ Chart z a
  geo : R.Geometry

def Rings (v : Pole) (x : Port z.E → ℝ) : Prop :=
  Tracks R.t v (flash z.E R.k (stdLight z.E x))

namespace Presto
open St
variable {R} (h : R.Presto)
include h

theorem mirror (side : Bool) : HMirror (R.ear side) := by
  obtain ⟨_,u,_⟩ := h.played
  intro p q i j
  have b := h.geo.bow u (ns_pan side i) (ns_pan side j)
  rw [pan_d] at b
  unfold ear; rtrop only [b,i.hdist j]

theorem near {p : Pano z} {m : Move} (a : R.Accepts p m) :
    (R.bow p).d (z.motion m (R.pair p)) ≺ 1 := by
  obtain ⟨_,u,_⟩ := h.played
  have b := h.geo.sharp u (R.accepts a.1) a
  rw [hdist_self] at b; unfold bow; rtrop only [b]

theorem hears (side : Bool) {p : Pano z} (b : NS p) :
    Sounding R.k (R.lane side) (R.t+p.b) (R.pair (pan side p)) := by
  obtain ⟨_,u,ch⟩ := h.played
  refine u.sounding ch (ns_pan side b) ?_
  have e : p.swap.a = p.b := by standardize; rfl
  cases side <;> simp [both,lane,pan,Course.row,Course.tail,clocks_a,clocks_b,e]

variable {v : Pole} {x : Port z.E → ℝ} {side : Bool} {c : ℕˢ} {η : ℝˢ} {T : Pick z.E}
variable (tr : R.Rings v x) (n : Glint z.E (R.lane side) c η) (j : Priced T)
include tr n j

theorem price {p : Pano z} (b : NS p) :
    z.rowQuery (R.lane side) (pound c v) T η (R.ear side p) =ₐ[2] topS.res (p.price (std x)) := by
  have f := scout_fair z.E b.pan_c
  have w := n.sails f tr b zero_lt_one
  rw [show (std (1:ℝ)) = 1 by standardize; rfl,mul_one] at w
  rw [ear,bow,tack,pan_c,ply,z.rowQuery_motion j]
  have e := (h.hears side b).echoes j (swept_bound p _ x f b 1) w
  rw [swept_sq _ _ _ (scout_spec ..)] at e
  rtrop only [e,(b.pan_price (ns_std x)).bounded]

/-- Normalized slope after changing to wick orientation. -/
theorem unit_slope (hx : x ≠ 0) (p : Panel (Port z.E))
    (F : z.Z.Pt) (l : (R.ear side (std p)).d F ≼ 1) :
    1 - topS.ofReal (Real.sqrt 3) * (R.ear side (std p)).d F ≤ₐ[2]
      z.rowQuery (R.lane side) (pound c v) T (η * std (p.price x)) F := by
  obtain ⟨g,r,u⟩ := swept_wick p hx
  have f : Fair z.E g := fair_of_ns _ (by rw [r]; exact ns_std _)
  have a : R.Accepts (pan side (std p)) (sail z.E R.k g) :=
    ⟨ns_pan _ (ns_std p),by rw [pan_c,HPanel.c_std,← r]; exact aboard_sail f⟩
  have s := h.hears side (ns_std p)
  have w := n.sails f tr (ns_std p) (p.price_pos hx)
  rw [u,flash_lash z.E s.ok] at w
  obtain ⟨Z,rfl⟩ := (z.motion (sail z.E R.k g)).bijective.2 F
  rw [z.rowQuery_motion j]
  have d := (R.bow (pan side (std p))).abs_d_sub
    (z.motion (sail z.E R.k g) (R.pair (pan side (std p)))) (z.motion (sail z.E R.k g) Z)
  rw [Arena.Obj.Iso.d] at d
  unfold ear at *
  have dd : (R.bow (pan side (std p))).d (z.motion (sail z.E R.k g) Z) =ₐ[2]
      (R.pair (pan side (std p))).d Z := by trop only [d,h.near a]
  refine AlmostLE.trans ?_ (s.slope j w Z (by trop only [dd,l]))
  trop only [dd.mul_left (show topS.ofReal (Real.sqrt 3) ≼ 1 by trop)]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Presto
