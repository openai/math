/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Area
public import OAI.NumberTheory.RankCircuits.Por.Machine

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

abbrev Grove.full (r : Grove) (z : Station) (a) := z.Y a r.p .canon

namespace Stage

variable (S : Stage F ξ ε r)
  {a b : Slot} {i j : ℤ} {w h : ℝˢ}

def root (ha : r.Tag ε i a) : S.Machine (r.full z.main a) where
  deck := (S.land ha).deck.retag (std i)
  flag := z.main.dyHome a r.p .canon (S.cold a)
  fit := by
    unfold Station.dyHome
    rw [Curve.Bundle.dy_eq _ S.has]
    exact (S.cold_fits a).map _

lemma root_cut (ha : r.Tag ε i a) (t) :
    (S.root ha).flag.cut t = z.main.paint a r.p .canon ((S.cold a).cut t) :=
  z.main.cut_dyHome _ S.has _ _

lemma root_depth (ha : r.Tag ε i a) (e) :
    (S.root ha).deck.depth e = z.main.powY a r.p .canon e :=
  (S.land ha).deck.retag_depth ..

set_option linter.unusedSectionVars false in
include S in
lemma width (ha : r.Tag ε i a) : Size (a.t*r.p.log) ε := by trop [r.log]

lemma rate_bar (ha : r.Tag ε i a) : S.rate (a.t*r.p.log) = z.main.G.res a.mu := by
  unfold rate Grove.panelMass Slot.mu
  rw [ha.ell]
  congr 1
  field_simp [r.log.1.ne']

lemma bar_block (ha : r.Tag ε i a) (H : Size h ε) :
    S.Block (a.t*r.p.log) h (r.tube z.main a h) :=
  ⟨S.width ha,H, by
    rw [S.rate_bar ha]
    exact (z.main.free_Y (S.live ha) S.has z.main.valid_canon).bar (S.pos H).le (S.below H)⟩


omit [PlaceAPI] in
lemma closed_rollIm {X : z.main.H.Obj} {p} (D : Deck z p X) (u) : D.Closed (X.rollIm u) := by
  intro _ _
  rw [Hom.image_rollIm]
  exact Sub.roll_le_rollIm ..

def barM (ha : r.Tag ε i a) (h) : S.Machine (r.tube z.main a h) :=
  (S.root ha).down (Obj.toBar_surjective ..)
    (by rw [toBar_ker]; exact closed_rollIm ..)

/-- Bar at any sized depth, scaled. -/
def bar (ha : r.Tag ε i a) (H : Size h ε) : Body S.board (r.tube z.main a h) :=
  (S.barM ha h).body (S.bar_block ha H).sized

lemma inlet (ha : r.Tag ε i a) (h) :
    Wire (S.root ha) (S.barM ha h) (r.into z.main a h) :=
  .down ..

lemma bar_base (ha : r.Tag ε i a) (H : Size h ε) :
    (S.bar ha H).base = z.main.barDy a r.p .canon (z.main.G.res h) (S.cold a) := rfl

lemma bar_mass (ha : r.Tag ε i a) (H : Size h ε) :
    (S.bar ha H).mass = span ε (a.t*r.p.log) * span ε h := (S.bar_block ha H).mass _

lemma bar_free (ha : r.Tag ε i a) (H : Size h ε) (t) :
    ((S.bar ha H).base.cut t).Free (z.main.G.res h) ((S.cold a).cut t).dim := by
  rw [S.bar_base,z.main.cut_barDy S.has]
  exact Curve.Bundle.barRed_free (z.main.home a .canon) S.has (S.pos H).le (S.below H) _


variable {u v : ℝˢ}

lemma bar_cut (ha : r.Tag ε i a) (H : Size h ε) (U : Size u ε)
    (l : z.main.G.res u ≤ z.main.G.res h) :
    Bridge (S.bar ha H) (S.bar ha U) ((r.full z.main a).barCut l) := by
  unfold bar
  apply Wire.bridge
  apply (S.inlet ha h).cancel
  convert S.inlet ha u using 1
  ext; rw [Hom.comp_apply]; exact barCut_toBar ..

lemma bar_split (ha : r.Tag ε i a) (H : Size h ε) (U : Size u ε) (V : Size v ε)
    (l : z.main.G.res u ≤ z.main.G.res h) (sum : h = u + v) :
    Split (S.bar ha H) (S.bar ha U) (S.bar ha V) ((r.full z.main a).barCut l) := by
  have eq : z.main.G.res h = z.main.G.res u + z.main.G.res v := by
    rw [sum, Scale.res_add (S.mod_size U) (S.mod_size V)]
  apply (S.bar_block ha H).split (S.bar_block ha U) (S.bar_block ha V)
    sum (S.bar_cut ha H U l) (S.bar_cut ha H V (by linarith [S.pos U]))
  intro t
  rw [(S.bar_free ha H t).dim, (S.bar_free ha U t).dim,
      (S.bar_free ha V t).dim, eq, add_mul]

  exact .of_le le_rfl
