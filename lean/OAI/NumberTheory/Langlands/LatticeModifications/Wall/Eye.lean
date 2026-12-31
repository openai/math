module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Marker
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Lens
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.View

/-!
# Trapping a marker

The strong entrance comparison brings the two strings together at
uniform positive depth. Thus even at a very deep search ball, it's
possible to use a booklet on a larger region, the fitted pairs over
an ordinary one-slot ball. This region still lies in a (perhaps much
shallower) positive-depth ball around the original strings. This
checks the trap requirement without replacing the posted price or
asserting arbitrary restrictions of booklets to be booklets.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Campaign
open Set Filter Topology Sampling Scene Duo AG

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {f : Fan S} {T : Trait S} {N : Precision S} {D : Setting R}
  (P : Dome D f) (e : Season f F)


lemma Scene.Booklet.congr {C : Scene S F} {B : Set C.Strings} {v w : C.Strings → ℝ}
    (b : C.Booklet B v) (h : EqOn v w B) :
    C.Booklet B w := by
  obtain ⟨I,f,x,a,pos,lt,inB,covers,t,cont,eq⟩ := b
  exact ⟨I,f,x,a,pos,lt,inB,covers,t,cont,fun z hz => (eq z hz).trans (h (inB z hz))⟩

namespace Season.Active

variable {e} (he : e.Active T N)
include he

private lemma wing {x : e.Pair} (hx : x ∈ e.here) {c} (hc : c ≤ e.L) :
    e.C.Near (.const c) (mate x false) (mate x true) :=
  Near.mono hx ((Shape.Depths.const_mono hc).trans
    (f.le_depths (by exact_mod_cast he.large) he.L_pos.le))

lemma eye_sub {x : e.Pair} {c} (mt : ∃ z ∈ e.here, z ∈ e.C.duo.ball x c) :
    e.eye (mate x false) c ⊆ e.C.duo.ball x (min c e.L) := by
  obtain ⟨z,hz,b⟩ := mt
  rintro y ⟨hy,d⟩
  have xz := duo_ball.mp (e.C.duo.antitone_ball x (min_le_left _ e.L) b)
  have left := e.C.antitone_ball _ (min_le_left _ e.L) d
  rw [duo_ball]
  intro i
  cases i
  · exact left
  exact Near.trans (xz true) (((he.wing hz (min_le_right ..)).symm.trans
      (Near.symm (xz false))).trans (Near.trans left (he.wing hy (min_le_right ..))))

end Season.Active

namespace Dome

abbrev lamp (e : Season f F) (w : S.duo.Panel → ℝ) : Lens e.C.duo := ⟨1,w,0⟩

lemma lamp_steady (w) (c) : (lamp e w).Steady c where
  harbor := zero_le_one
  bounded := ⟨0,fun _ => (abs_zero (α := ℝ)).le⟩
  plateau _ _ _ := rfl

variable {P e} [Roofs] [SteadyRoofs] [BrowseRoofs]

lemma trap_marker (h : P.Excellent T N) (he : e.Active T N)
    (w j) (d : P.Fees) : (lamp e w).Trap (P.marker e j d) := by
  intro a x c hc vc
  have fit y (lo : 0 < P.marker e j d a y) : y ∈ e.here :=
    by_contradiction fun n => lo.ne' (P.marker_away _ _ _ _ n)
  by_cases mt : ∃ z ∈ e.here, z ∈ e.C.duo.ball x c
  · refine ⟨e.eye (mate x false) c, fun y hy p => ⟨fit y p, duo_ball.mp hy false⟩,
      ⟨_, lt_min hc he.L_pos, he.eye_sub mt⟩, ?_, ?_⟩
    · obtain ⟨r,b⟩ := (SteadyRoofs.survey h he).plateau
      refine ⟨max c r, lt_of_lt_of_le hc (le_max_left ..), ?_⟩
      intro y hy z hz
      exact ⟨(b hy.1 z (e.C.duo.antitone_ball _ (le_max_right ..) hz)).1,
        Near.trans hy.2 (duo_ball.mp (e.C.duo.antitone_ball _ (le_max_left ..) hz) false)⟩
    · intro _
      apply (h.view he _ hc vc a j d).congr
      intro y hy
      exact ((sub_zero _).trans (P.marker_here _ _ _ _ hy.1)).symm
  exact ⟨∅, fun y hy p => False.elim (mt ⟨y,fit y p,hy⟩),
    ⟨1,one_pos,empty_subset _⟩, ⟨1,one_pos,fun _ hy => False.elim hy⟩,
    fun ⟨_,hy⟩ => False.elim hy⟩

end Dome
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
