module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameBase
public import OAI.NumberTheory.Transcendence.Deep.Leading.DlogD
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmHB
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs

/-! # Frames for the multiplicative group

We take the Betti frame dual to the positive loop, and the de Rham
frame given by the logarithmic differential of the standard coordinate.
-/

@[expose] public section
noncomputable section

open Module Matrix OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Cell

namespace AlgebraicGeometry.Gm

class PeriodDlog : Prop where
  hbEquiv_period {k : Type} [Field k] (s : k →+* ℂ) :
    hbEquiv (Sp.pt s) ℂ ((single (Gm k)).period s 1 (dlogD k)) = tatePeriod

variable {k l m : Type} [Field k] [Field l] [Field m]
variable (s : k →+* ℂ)

abbrev along (u : k →+* l) : Along (single (Gm l)) (single (Gm k)) (Sp.map u) :=
  Along.singleCart (cart (Sp.map u))

lemma isCart_along (u : k →+* l) : (along u).IsCart :=
  Along.isCart_singleCart _

lemma along_comp (u : k →+* l) (v : l →+* m) (w : k →+* m) (h) :
    (along v).comp' (along u) _ h = along w := by
  simp only [along, Along.singleCart, Along.single_comp']
  have : CategoryTheory.CategoryStruct.comp (cart (Sp.map v)).hom (cart (Sp.map u)).hom =
      (cart (Sp.map w)).hom := by
    rw [← h, cart_comp]
    rfl
  simp only [this]

lemma hbEquiv_along (u : k →+* l) {s : (Sp k).pt ℂ} {t : (Sp l).pt ℂ}
    (h : (Sp.map u).pt t = s) (R : Type) [CommRing R] (a) :
    hbEquiv t R ((along u).pullB R 1 h a) = hbEquiv s R a := by
  subst s
  exact (congrArg (bettiEquiv t)
    (Along.singleB_pullB_cart R 1 rfl (cart (Sp.map u)) a)).trans
      (bettiEquiv_pull_of_coord ((cart (Sp.map u)).an (s := t) rfl)
        (fun x => ptEquiv_cart_pt _ x) _)

lemma along_hbBasis (u : k →+* l) {s : (Sp k).pt ℂ} {t : (Sp l).pt ℂ}
    (h : (Sp.map u).pt t = s) (R : Type) [CommRing R] (i) :
    (along u).pullB R 1 h (hbBasis s R i) = hbBasis t R i := by
  apply (hbEquiv t R).injective
  rw [hbEquiv_along, hbEquiv_hbBasis, hbEquiv_hbBasis]

include s in
lemma finrank_HD [Frames.Existence] : finrank k ((single (Gm k)).HD 1) = 1 :=
  (finrank_eq_one_iff Unit).mpr ⟨(Frames.ofB (hbBasis (Sp.pt s) ℚ)).d⟩

variable [PeriodDlog]

include s in
lemma dlogD_ne_zero : dlogD k ≠ 0 := by
  intro e
  exact tatePeriod_ne_zero (by rw [← PeriodDlog.hbEquiv_period s, e, map_zero, map_zero])

variable [Geo.Comparison]

include s in
lemma span_dlogD : k ∙ dlogD k = ⊤ :=
  (finrank_eq_one_iff_of_nonzero _ (dlogD_ne_zero s)).mp (finrank_HD s)

/-- Positive loop and dlog frames. -/
def frames : (single (Gm k)).Frames s 1 Unit where
  b := hbBasis (Sp.pt s) ℚ
  d := Basis.mk (v := fun _ => dlogD k)
    (linearIndependent_unique_iff.mpr (dlogD_ne_zero s))
    (by rw [Set.range_const, span_dlogD s])

lemma frames_b : (frames s).b = hbBasis (Sp.pt s) ℚ := rfl

lemma frames_d (i) : (frames s).d i = dlogD k := by
  simp [frames]

lemma frames_bc (i) : (frames s).bc i = hbBasis (Sp.pt s) ℂ i :=
  post_hbBasis (Sp.pt s) (algebraMap ℚ ℂ) i

lemma frames_bcBasis : (frames s).bcBasis = hbBasis (Sp.pt s) ℂ :=
  DFunLike.ext _ _ fun i => ((frames s).bcBasis_apply i).trans (frames_bc s i)

lemma frames_period_inv : (frames s).period⁻¹ = Groups.gl1.symm tatePeriodUnit := by
  ext i j
  rw [Frames.period_inv_apply, frames_bcBasis, hbBasis_repr, frames_d, PeriodDlog.hbEquiv_period]
  rfl

lemma frames_period : (frames s).period = (Groups.gl1.symm tatePeriodUnit)⁻¹ := by
  rw [← frames_period_inv s, inv_inv]

variable {s}

lemma frames_along (u : k →+* l) {t : l →+* ℂ} (h : t.comp u = s) :
    (frames s).along (isCart_along u) h = frames t := by
  apply Frames.ext <;> refine DFunLike.ext _ _ fun i => ?_
  · rw [Frames.along_b, frames_b, frames_b, along_hbBasis]
  · rw [Frames.along_d, frames_d, frames_d]
    exact bc_dlogD _

end AlgebraicGeometry.Gm

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.FrameRule.Natural

variable [Gm.PeriodDlog] [Geo.Comparison]
variable {K : IntermediateField ℚ ℂ} {I : Type*} {R : FrameRule K I}

lemma gm_frames (hR : R.Natural)
    {k : Type} [Field k] {s : k →+* ℂ} (hs : LandsIn s K) :
    R.obj (Gm.frames s) = R.obj (Gm.frames (algebraMap ℚ ℂ)) := by
  have : CharZero k := s.charZero
  simpa only [Gm.frames_along] using
    hR.obj_along (Gm.isCart_along (algebraMap ℚ k)) (Subsingleton.elim ..)
      hs (Gm.frames (algebraMap ℚ ℂ))

end OAI.NumberTheory.Transcendence.MumfordTate.FrameRule.Natural
