module
public import OAI.NumberTheory.Langlands.LatticeModifications.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.AtStd
public import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels

/-! # Change of standard frame -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Port

open Langlands
open Langlands.AG Space Langlands.Witt uAtlas Gauge

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E}
    {w : List (Step n E)} {l u : ℕ∞}
    {A B : CommAlgCat.{0} k}
open isoJet

variable (p k w) in
abbrev pathsHere := pb (chain.src p k w) (latSpace.stdHom ..)

variable (p k σ w) in
def trailHere (l : ℕ∞) : std p k σ w l ⟶ pathsHere p k w where
  app x := ⟨(x.val.1.path,()),std_src x⟩
  naturality _ _ := rfl

variable (σ) in
def sew (y : pathsHere p k w A) (j : isoJet p k n E l A)
    (h : (src ..).app j = latSpace.std p n E A)
    (h' : (tgt ..).app j = y.val.1.tgt) : std p k σ w l A :=
  ofBase ⟨latSpace.std p n E A, y.val.1, j, (Eq.trans y.property (latSpace.F_std ..).symm),
    h,h'⟩ rfl

omit [Finite E] in
lemma clutch_start (x : std p k σ w l A) :
    (src ..).app x.val.1.clutch = latSpace.std p n E A :=
  x.val.1.start.trans (std_base x)

variable (p k σ w l) in
lemma trail_zar : ZarSurj (trailHere p k σ w l) := by
  intro A y
  refine (ends_zarSurj (l := l) (latSpace.std p n E A, y.val.1.tgt)).mono ?_
  rintro B φ ⟨j,hj⟩
  refine ⟨sew σ ((pathsHere ..).map φ y) j ?_ ?_,rfl⟩
  · exact (congrArg Prod.fst hj).trans (latSpace.map_std ..)
  · exact congrArg Prod.snd hj

omit [Finite E] in
lemma clasp_ext {x y : std p k σ w l A}
    (h : (trailHere ..).app x = (trailHere ..).app y) (e : x.val.1.clutch = y.val.1.clutch) :
    x = y :=
  std_ext (returnLeg.ext ((std_base x).trans (std_base y).symm)
    (congrArg (fun z => z.val.1) h) e)

variable (hl : 0 < l)

def reset (x : std p k σ w l A) (g : jetPerf p k n E l A) :
    std p k σ w l A :=
  sew σ ((trailHere ..).app x)
    (follow ((jetPerf.arrow _ _ _ _ hl).app g) x.val.1.clutch
      ((jetPerf.tgt_arrow ..).trans (clutch_start x).symm))
    ((src_follow ..).trans (jetPerf.src_arrow ..)) ((tgt_follow ..).trans x.val.1.finish)

lemma clasp_reset (x : std p k σ w l A) (g : jetPerf p k n E l A) :
    (reset hl x g).val.1.clutch =
      follow ((jetPerf.arrow _ _ _ _ hl).app g) x.val.1.clutch
        ((jetPerf.tgt_arrow ..).trans (clutch_start x).symm) := rfl

lemma cancel_follow (a b j : isoJet p k n E l A) (e e')
    (h : follow a j e = follow b j e') : a = b := by
  have r := (src_reverse_app j).symm
  have s := assoc_follow a _ _ e r
  have t := assoc_follow b _ _ e' r
  simp only [follow_reverse,follow_refl,h] at s t
  exact s.symm.trans t

lemma reset_inj (x : std p k σ w l A) :
    Function.Injective (reset hl x) := by
  intro g g' e
  have h := congrArg (fun z => z.val.1.clutch) e
  rw [clasp_reset,clasp_reset] at h
  exact (jetPerf.arrow_square hl).app_ext (cancel_follow _ _ _ _ _ h) rfl

lemma reset_surj {x y : std p k σ w l A} (e : (trailHere ..).app x = (trailHere ..).app y) :
    ∃ g, reset hl x g = y := by
  let a := x.val.1.clutch
  let b := y.val.1.clutch
  have t : (tgt ..).app b = (src ..).app ((reverse ..).app a) := by
    rw [src_reverse_app]
    exact y.val.1.finish.trans ((congrArg (fun z => z.val.1.tgt) e.symm).trans x.val.1.finish.symm)
  obtain ⟨g,hg⟩ := jetPerf.arrow_surj hl
    ((src_follow _ _ t).trans (clutch_start y)) ((tgt_follow ..).trans
      ((tgt_reverse_app ..).trans (clutch_start x)))
  refine ⟨g, clasp_ext (show (trailHere ..).app x = _ from e) ?_⟩
  have q := assoc_follow _ _ _ t (tgt_reverse_app a)
  simp only [reverse_follow,follow_refl] at q
  simp only [clasp_reset,hg]
  exact q

lemma reset_one (x : std p k σ w l A) : reset hl x 1 = x :=
  clasp_ext rfl (by simp only [clasp_reset,jetPerf.arrow_one,refl_follow])

lemma reset_map (φ : A ⟶ B) (x : std p k σ w l A) (g : jetPerf p k n E l A) :
    (std ..).map φ (reset hl x g) = reset hl ((std ..).map φ x) ((jetPerf ..).map φ g) :=
  clasp_ext rfl (by
    change (isoJet ..).map φ (reset hl x g).val.1.clutch = _
    simp only [clasp_reset,Hom.naturality,map_follow]
    rfl)

lemma reset_lower (le : l ≤ u) (hu : 0 < u) (x : std p k σ w u A)
    (g : jetPerf p k n E u A) :
    (lowerStd le).app (reset hu x g) =
      reset hl ((lowerStd le).app x) ((jetPerf.lower le).app g) :=
  clasp_ext rfl (by
    change (lower le).app (reset hu x g).val.1.clutch = _
    simp only [clasp_reset, lower_follow, ← jetPerf.lower_arrow hl le]
    rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Port
