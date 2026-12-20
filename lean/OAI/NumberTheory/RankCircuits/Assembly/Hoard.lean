/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.VF.Post
public import OAI.NumberTheory.RankCircuits.Assembly.Stamps
public import OAI.NumberTheory.RankCircuits.Assembly.Swept

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open ScaleSeq Param SQ Filter St

namespace Cab

local notation "g" => z.main.G
local notation "cap" => 20 * deskScale.v
local notation "ι" => z.main.G.ofReal

variable {ε : ℝˢ}

abbrev _root_.OAI.NumberTheory.RankCircuits.Assembly.Gear.east {r} (G : Gear r) (v) :=
  x r G.m v

/-- Section at width w. -/
def land (F : Cab z) (w) (p : Param) := (F.ret (std p)).K w

/-- Global section. -/
abbrev head (F : Cab z) (p : Param) := F.land z.torque.len p

/-- Horizontal prices. -/
structure Hoard (F : Cab z) (G : Gear z.rankR) (v : ℝ) (ε : ℝˢ) : Prop where
  pace : Pace ε
  rich (w) : VF.Regular w →
    sectionCost z w (F.land w (y v)) ≤ₐ[(z.main.G.res ε)⁻¹] ι z.rankR
  keep (w) : VF.Regular w → ∀ B, Obj.Flag.box B (cap) →
    ι (Swept.opt G) ≤ₐ[(z.main.G.res ε)⁻¹]
      sectionCost z w B + ι G.m / 2 * B.nd (F.land w (G.east v)) ^ 2
  global :
    ι (Swept.opt G) =ₐ[(z.main.G.res ε)⁻¹] ι z.rankR + ι G.m / 2 *
      (F.head (y v)).nd (F.head (G.east v)) ^ 2

variable (F : Cab z)

lemma land_box (w) (p : Param) : (F.land w p).box amplitude :=
  (F.dawn_ret (ns_std p)).boxK _

lemma land_lamp {s} (hs : s.Good gS) (p : Param) :
    gS.Tiny ((F.land s.mu p).nd (F.lamp s (std p))).val := by
  have k : (F.land s.mu p).nd₁ (F.lamp s (std p)) =ₐ[z.main.G.res gS.v] 0 := by
    rw [Flag.nd₁_eq]
    rw [show (z.main.V s.mu).volumeUnit = z.main.G.res s.mu from
      z.main.volumeUnit_X (s:=s) (by trop only [hs])]
    exact (F.dawn_ret (ns_std p)).criticalD (by trop only [hs]) (by trop only [hs])
  apply (((F.land_box _ _).fits (by trop only)).tiny_nd_iff
    ((F.lamp_box s (ns_std p)).fits (by trop only))).mpr
  rtrop only [k]

end Cab

omit [PlaceAPI]

lemma nd_stable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X Y X' Y' : V.Flag}
    (h : g ≤ G) (x : X.Fits g) (y : Y.Fits g)
    (n : g.Tiny (X.nd X').val) (m : g.Tiny (Y.nd Y').val) :
    X.nd Y ^ 2 =ₐ[G.res g.v] X'.nd Y' ^ 2 := by
  rw [AlmostEq,sq_sub_sq]
  rtrop only [h,n,m,x.nd y,X.abs_nd_sub_pair X' Y Y']

lemma slow_pace : ∀ᶠ ε in Slow, Pace ε := by
  filter_upwards [slow_lt deskScale (by trop only),slow_pos,slow_tiny] with ε p a b
  trop
