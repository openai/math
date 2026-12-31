module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Eyepiece.Tooth
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Monocle.FeePass
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Exhibit.Lands

/-! # The old-seed bridge -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


-- Station composites.
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {U : UFrame I} {F : Face} {m : T.Records}
  {c : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {w : (x.scene U F m).seed.Obj}
  {b : x.Buttons} {s : ℕ → ℕ}
  {X : (x.venue U c F m).C.Obj} {f : X ⟶ ((x.scene U F m).gen c).obj w}
  {P Q R : Paint x m}

variable {n : T.Records} {G : Face}
    {e : (x.scene U F m).seed.Map (x.scene U G n).seed}
    {t : Narrow x} {a : ℚ}

variable {σ : Type} [Fintype σ] {d : σ → ℕ}

namespace Eyepiece

variable (k : Eyepiece e t a d) (dsp : Exhibit w c Y d)


set_option backward.isDefEq.respectTransparency.types false in
/-- Bridge to old bare film at width-covering stencil.
We should exhibit links with landing in old vault. -/
structure Bridge where
  enters : dsp.st.route.Enters (orthant σ) F.cone
  covers : dsp.st.Covers F.cone
  route u : k.s.route u = F.route G (dsp.st.route u)
  soft : ∃ u, k.s.Soft G.cone u
  links : k.bareRoll.Match dsp.film


namespace Bridge

variable {k dsp}
    (u : k.Bridge dsp) (v : Monocle t U G a n)

def Reaches (y : ℚ) (P : Paint x m) :=
  ∀ᶠ h : σ → ℚ in atTop,
    ∃ (z : dsp.slot h),
    ∃ val : Monocle.Val U G a n (k.seat (w,y) (bundle d h)),
      Exhibit.Lands z P (v.fee val ≫ₐ (u.links.iso w _ z.live).hom)

variable (ha : 0 < a) {j : ℕ} (pr : (t.bill U G a n).Stocked j)

/-- Full reel match on the paid yaw zero. -/
abbrev tie : ((k.paidRoll.post (v.mint Y).up).pre (clasp t a e)).Match (dsp.film.post Y.up) :=
  ((k.join v ha pr).trans u.links).post Y.up

variable {h : σ → ℚ} (z : dsp.slot h) {y : ℚ} (hy : 0 ≤ y)
    (val : Monocle.Val U G a n (k.seat (w,y) (bundle d h)))

lemma tie_matches :
    (k.paidRoll.post (v.mint Y).up).stroke (tooth t a e w hy) (bundle d h) ≫
      ((u.tie v ha pr).iso w _ z.live).hom =
    Y.up.map (v.fee val ≫ₐ (u.links.iso w _ z.live).hom) := by
  let l := u.links.live z.live
  refine (Y.up.map_comp _ _).symm.trans (congrArg Y.up.map ?_)
  exact (Mor.seq_assoc ..).symm.trans
    (congrArg (· ≫ₐ _) (k.redeem v ha pr hy l val.live))

omit [Serre.Available] in
private lemma isoMonic {C : Ac} [Abel C] {U V : C} (i : U ≅ V) :
    Mor.Monic i.hom :=
  IsoA.hom_monic ⟨i.hom,i.inv,i.hom_inv_id,i.inv_hom_id⟩

lemma tie_good [RoofLaw]
    (land : Exhibit.Lands z P (v.fee val ≫ₐ (u.links.iso w _ z.live).hom))
    (ck : dsp.Check P f z) :
    Same (Exhibit.traceFrame z f)
      ((k.paidRoll.post (v.mint Y).up).stroke (tooth t a e w hy) (bundle d h) ≫
        ((u.tie v ha pr).iso w _ z.live).hom) ∧
      Green Y.metal (Exhibit.traceFrame z f) := by
  erw [tie_matches u v ha pr z hy val]
  exact Exhibit.lands_frame z ck land ((v.fee_monic _).seq (isoMonic _))

end Bridge
end Eyepiece
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
