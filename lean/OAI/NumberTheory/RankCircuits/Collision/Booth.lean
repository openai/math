/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Lens.Tiles
public import OAI.NumberTheory.RankCircuits.Collision.Phrase
public import OAI.NumberTheory.RankCircuits.Collision.Tuneup
public import OAI.NumberTheory.RankCircuits.Collision.Encore
public import OAI.NumberTheory.RankCircuits.Echo.Diagnostic

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

section
omit [PlaceAPI]
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}

lemma Dark.restrict {X X' : V.Flag} {Y : W.Flag}
    (h : Dark g X X') {f : V ⟶ₕ W} (s : f.Surjective)
    {i : W ⟶ₕ V} (e : f.comp i = Hom.id W)
    (p : Hears g X' f Y) (q : Hears g Y i X') :
    Dark g (s.push X) Y := by
  refine ⟨?_, ?_⟩
  · rw [Hears, Flag.leak_id, s.over_push_eq]
    exact h.left p
  · rw [← e]
    exact (h.right q).trans (Hears.via (s.via_push _))

lemma Dark.unison {X Y : V.Flag} (h : Dark g X Y)
    (v : Room g V) (x : X.Fits g) (y : Y.Fits g) : Unison X Y := by
  rtrop only [h.nd v x y]
end

namespace Compass
open Pas

include R
lemma zoom : Zoom z.main.G ε := by trop [R.tangent]

def side (_R : Compass F ξ ε) (P : Phrase) (χ : Color) :
    Square.Prism.Side z.main :=
  ⟨P.q.slot ε, ε * std P.D, F.lamp _ y₀, F.ideal P.d P.q P.j ε χ⟩

variable {s : Slot} {P : Phrase}

lemma alive (P : Phrase) : z.main.Live (P.q.slot ε) := by trop [R.rad.good P.q]

lemma piece (r : s.RadSub (P.q.slot ε)) : Piece z.main s (P.q.slot ε) :=
  ⟨R.alive P, r.le, r.2.2⟩

variable (h : Sector ξ ε s) (r : s.RadSub (P.q.slot ε)) (χ : Color)
include h r

lemma base_eq : (R.side P χ).base s = F.lamp s y₀ := by
  ext1
  change (z.main.arcFlags _ _ (F.lamp (P.q.slot ε) y₀)).cut _ = _
  rw [z.main.cut_arcFlags (R.alive P) r.le]
  exact (F.dawn_ret (ns_std _)).res (by trop [R.rad.good P.q]) (by trop [R.good h]) r.le _

variable [SQ.Passage]

lemma plays_head :
    R.zoom.Plays (F.twist χ s) ((R.side P χ).base s) (R.y s) := by
  rw [R.zoom.plays_iff,R.base_eq h r]
  change Unison _ ((F.twist χ s).move (F.base ε y₀ s))
  rw [← F.base_eq R.eps]
  have y := (R.y_file h).fits
  exact (Dark.of_smul _ (F.twist_hears (R.spot h) χ)).symm.unison
    (R.venue h).toRoom y (y.map _)

lemma plays_input :
    R.zoom.Plays (F.twist χ s) ((R.side P χ).vote s) (R.vote P s (iid lane)) := by
  rw [R.zoom.plays_iff]
  change Unison
    ((z.main.arcFlags (P.q.slot ε) s _).scale ε⁻¹ _)
    (F.twist χ s • F.page P.d P.q P.j ε s)
  have p := R.piece r
  have v := R.rad.spot P.q
  have w := R.spot h
  have g : s.Good gR := by trop [R.good h]
  rw [z.main.arcFlags_eq p.live r.le,← CutMap.map_scale]
  have a := F.page_hears P.d P.q P.j v w χ
    (F.stage_res v w.good p.le) (link_res z p.live p.le)
  have b := F.page_hears P.d P.q P.j w v χ
    (F.stage_inc v w.good p) ⟨p.live.mono p.le,p.live,p.inc_br⟩
  have u := ((F.wavy P.d P.q P.j R.rad χ).replay R.invMod).restrict
    (z.main.res_surj p.live p.le) p.res_inc (a.weaken (by trop)) (b.weaken (by trop))
  exact u.unison (roomR g)
    (((F.fitIdealR _ _ _ R.rad χ).scale R.rad.2.2).map _)
    ((F.fitPageR _ _ _ R.rad g).map (F.twist χ s).cutMap)

end Compass
end OAI.NumberTheory.RankCircuits.Collision
