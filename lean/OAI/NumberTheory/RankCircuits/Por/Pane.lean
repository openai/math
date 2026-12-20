/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Node
public import OAI.NumberTheory.RankCircuits.Echo.Exposure
public import OAI.NumberTheory.RankCircuits.Echo.Diamond

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

abbrev Grove.room (r : Grove) (z : Station) (w h) := (r.pane w h).chamber z

namespace Stage

variable (S : Stage F ξ ε r)
  {a b : Slot} {i j : ℤ} {w h : ℝˢ}

lemma shutter_ker (ha : r.Tag ε i a) (f : (r.pane w h).Fits z.main a) {e}
    (bill : w =ₐ[z.main.sharp.v] z.main.fare r.p (e : ℕˢ)) :
    ((r.pane w h).shutter z.main a).ker =
      ((S.root ha).deck.depth e).range ⊔ (r.full z.main a).rollIm (z.main.G.res h) := by
  rw [f.shutter_ker bill,f.ok.depth,S.root_depth]

private lemma relay (K : Deck z r.p (r.room z.main w h))
    (ha : r.Tag ε i a) (hb : r.Tag ε j b)
    (f : (r.pane w h).Fits z.main a) (g : (r.pane w h).Fits z.main b) (ij : i < j) :
    (S.root ha).deck.Link K ((r.pane w h).shutter z.main a) ↔
      (S.root hb).deck.Link K ((r.pane w h).shutter z.main b) := by
  have pair := S.pairing ha hb ij
  have see : (r.pane w h).Sees z.main a b := ⟨f,g,_,pair⟩
  rw [← see.iris_lo, ← see.iris_hi]
  have l := (S.lo_wire ha hb ij).link
  have k := S.hi_link ha hb ij
  exact ⟨fun h => (l.cancel (z.main.lo_surj pair) h).comp k,
    fun h => (k.cancel (z.main.hi_surj pair) h).comp l⟩


variable (W : Size w ε) (H : Size h ε)
include W H

lemma exists_deck :
    ∃ K : Deck z r.p (r.room z.main w h),
      ∀ {i a} (ha : r.Tag ε i a), (r.pane w h).Fits z.main a →
        (S.root ha).deck.Link K ((r.pane w h).shutter z.main a) := by
  obtain ⟨a,ha,f,_⟩ := S.fitting W H 0
  have closed : (S.root ha).deck.Closed ((r.pane w h).shutter z.main a).ker := by
    rw [S.shutter_ker ha f f.ok.step]
    exact .sup ((S.root ha).deck.link_depth _).closed_range (closed_rollIm ..)
  refine ⟨(S.root ha).deck.down f.shutter_surj closed, ?_⟩
  intro j b hb g
  obtain ⟨c,hc,k,_⟩ := S.fitting W H (max 0 j + 1)
  rw [S.relay _ hb hc g k (by omega), ← S.relay _ ha hc f k (by omega)]
  exact Deck.link_down ..

def rectM : S.Machine (r.room z.main w h) where
  deck := (S.exists_deck W H).choose
  flag := (r.pane w h).plate z.main (S.sectionY w)
  fit := by
    rw [(S.ok W H).plate_eq]
    exact (S.section_fits _).map _

lemma shutter_link (ha : r.Tag ε i a) (f : (r.pane w h).Fits z.main a) :
    (S.root ha).deck.Link (S.rectM W H).deck ((r.pane w h).shutter z.main a) :=
  (S.exists_deck W H).choose_spec ha f


lemma rect_block : S.Block w h (r.room z.main w h) := by
  refine ⟨W,H,?_⟩
  have u := S.ok W H
  have x := u.free
  rw [u.depth] at x
  exact x

/-- Chamber body, scaled. -/
def rect : Body S.board (r.room z.main w h) :=
  (S.rectM W H).body (S.rect_block W H).sized

lemma rect_mass : (S.rect W H).mass = span ε w * span ε h :=
  (S.rect_block W H).mass _

lemma rect_cut (t) :
    (S.rect W H).base.cut t =
      (r.pane w h).plateCut z.main ((S.sectionY w).cut t) :=
  (S.ok W H).cut_plate _ _
