module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Palette
public import OAI.NumberTheory.EllipticRank.Low.Ruby
public import OAI.NumberTheory.EllipticRank.Low.Layers

/-!
# Palette through cooling films
-/

@[expose] public section
noncomputable section



open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.HX.Obj
set_option synthInstance.maxSize 4096

namespace OAI.NumberTheory.RankCircuits.HX.Palette

variable {G : Scale} {k : Sig G} {H : HX G k} {I : Type}
    (P : Palette H I) (s : Set I) {X Y : H.Obj}

theorem part_image (f : X ⟶ₕ Y) (U : X.Sub) :
    P.part s (f.image U) = f.image (P.part s U) := by
  have e : (P.proj s Y).comp f = f.comp (P.proj s X) := by
    ext x; rw [Hom.comp_apply,Hom.comp_apply,P.natural_apply]
  rw [← image_proj, ← image_proj, ← Hom.image_comp, e, Hom.image_comp]

theorem inf_part (U : X.Sub) : P.part s ⊤ ⊓ U = P.part s U := by
  refine le_antisymm ?_ (le_inf (P.part_mono s le_top) (P.part_le s U))
  rw [← image_proj _ _ U]
  intro o x h
  obtain ⟨hx,hU⟩ := Sub.mem_inf.mp h
  exact Hom.mem_image.mpr ⟨_,hU,P.proj_of s hx⟩

end OAI.NumberTheory.RankCircuits.HX.Palette

namespace OAI.NumberTheory.EllipticRank.Low

variable {I : Type}

namespace Film
attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a : r.sig.Wire} (P : Palette h.B I) (s : Set I)

theorem ext_still {U V : Film h a} (e : ∀ j, U.still j = V.still j) : U = V :=
  Film.ext (funext e)

theorem still_sup (U V : Film h a) (j) :
    (U ⊔ V).still j = U.still j ⊔ V.still j :=
  Sub.zone_injective (by rw [Sub.zone_sup]; exact frame_sup ..)

set_option backward.isDefEq.respectTransparency false in
def painted (U : Film h a) : Film h a where
  still j := P.part s (U.still j)
  legal_still := by
    let T := P.part s U.montage
    have e (j) : P.part s (U.still j) = (Hom.eval (h.room a) j).image T := by
      rw [show T = P.part s U.montage from rfl, ← P.part_image, montage, Hom.image_eval_pi]
    rw [funext e]
    legal

theorem still_painted (U : Film h a) (j) :
    (U.painted P s).still j = P.part s (U.still j) := rfl

theorem frame_painted (U : Film h a) (j) :
    (U.painted P s).frame j = P.pick s (U.frame j) ⊔ (h.room a j).den := rfl

end Film
namespace Booth

variable {b : Booth} {a : b.W} (P : Palette b.Q.H I) (s : Set I)

def painted (u : b.H.Zone a) : b.H.Zone a :=
  b.q.showFilm b.t (Film.painted P s ⊤) ⊓ u

variable {U : Film b.hot a} {u : b.H.Zone a}

theorem screenPaint (e : Screens U u) :
    Screens (U.painted P s) (painted P s u) := by
  rw [show U.painted P s = Film.painted P s ⊤ ⊓ U from Film.ext_still fun _ =>
    (P.inf_part s _).symm]
  exact (b.q.screen ..).inf e

theorem screens_eq {V : Film b.hot a} {v : b.H.Zone a}
    (f : Screens U u) (g : Screens V v) (h : U = V) : u = v :=
  f.unique (h ▸ g)

def cool : Palette b.H I where
  pick s := painted P s
  mono _ _ _ _ h := inf_le_inf_left _ h
  univ u := by
    obtain ⟨_,e⟩ := Screens.exists_rep u
    exact screens_eq (screenPaint _ _ e) e (Film.ext_still fun _ => P.part_univ _)
  union s t _ u := by
    obtain ⟨_,e⟩ := Screens.exists_rep u
    exact screens_eq (screenPaint _ _ e)
      ((screenPaint _ _ e).sup (screenPaint _ _ e)) <|
      Film.ext_still fun _ => by rw [Film.still_sup]; exact P.part_union ..
  disjoint s _ u := by
    obtain ⟨_,e⟩ := Screens.exists_rep u
    exact screens_eq ((screenPaint _ _ e).inf (screenPaint _ _ e)) Screens.bot
      (Film.ext_still fun _ => P.part_disjoint ..)
  sends s _ _ u f := by
    obtain ⟨_,e⟩ := Screens.exists_rep u
    exact (screens_eq (screenPaint _ _ (e.image f)) ((screenPaint _ _ e).image f)
      (Film.ext_still fun _ => P.part_image ..)).ge

theorem screenCool (e : Screens U u) :
    Screens (U.painted P s) ((cool P).pick s u) :=
  screenPaint P s e

end Booth
end OAI.NumberTheory.EllipticRank.Low
