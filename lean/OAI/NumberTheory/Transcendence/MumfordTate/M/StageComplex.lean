module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.StageCell
public import OAI.NumberTheory.Transcendence.Geo.An.QLine
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-!
# Complex plane of a stage
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace OAI.NumberTheory.Transcendence.Curves.Line

variable (L : Line ℚ)

lemma basePlane_valMem (p : (Sp L.R).pt ℂ) :
    p.toRingHom L.t ∈ U (L.poles (algebraMap ℚ ℂ)) :=
  mt (L.mem_poles _ _).mp (L.eval_isUnit
    ⟨p.toRingHom, DFunLike.congr_fun (Subsingleton.elim (p.toRingHom.comp _) _)⟩).ne_zero

lemma basePlane_unit (z : U (L.poles (algebraMap ℚ ℂ))) :
    IsUnit (L.d.eval₂ (algebraMap ℚ ℂ) (z : ℂ)) :=
  Ne.isUnit (mt (L.mem_poles _ _).mpr z.prop)

lemma basePlane_qLine (p : (Sp L.R).pt ℂ) :
    (Sp.map (algebraMap ℚ[X] L.R)).pt p = Sp.qLine (p.toRingHom L.t) := by
  apply Sp.qLine.symm.injective
  rw [Sp.qLine.symm_apply_apply, Sp.qLine_symm_apply]
  simp [t]

lemma basePlane_embedding :
    Topology.IsEmbedding (fun p : (Sp L.R).pt ℂ => p.toRingHom L.t) := by
  have : IsOpenImmersion (Sp.map (algebraMap ℚ[X] L.R)) :=
    IsOpenImmersion.of_isLocalization L.d
  convert Sp.qLine.symm.isEmbedding.comp
    (Sp.map (algebraMap ℚ[X] L.R)).isOpenEmbedding_pt.isEmbedding using 1
  funext p
  rw [Function.comp_apply, basePlane_qLine, Homeomorph.symm_apply_apply]

def basePlane : U (L.poles (algebraMap ℚ ℂ)) ≃ₜ (Sp L.R).pt ℂ where
  toFun z := Sp.pt (L.eval _ _ (L.basePlane_unit z)).toRingHom
  invFun p := ⟨_, L.basePlane_valMem p⟩
  left_inv z := by
    apply Subtype.ext
    simp
  right_inv p := by
    apply L.basePlane_embedding.injective
    simp
  continuous_invFun := L.basePlane_embedding.continuous.subtype_mk _
  continuous_toFun := by
    rw [L.basePlane_embedding.continuous_iff]
    simp [Function.comp_def]
    exact continuous_subtype_val

lemma basePlane_apply (z) :
    L.basePlane z = Sp.pt (L.eval _ _ (L.basePlane_unit z)).toRingHom := rfl

lemma basePlane_symm_apply (p) : (L.basePlane.symm p : ℂ) = p.toRingHom L.t := rfl

@[simp] lemma basePlane_t (z) : (L.basePlane z).toRingHom L.t = z := by
  rw [← basePlane_symm_apply, Homeomorph.symm_apply_apply]

end OAI.NumberTheory.Transcendence.Curves.Line

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Stage

variable (S : Stage) {A : Type} [CommRing A] [Algebra ℚ A]
  {s : A →+* ℂ} {x : A} {z : S.base.plane}

abbrev planeOrd : S.base.plane ≃ₜ (Sp S.R).pt ℂ :=
  S.C.line.basePlane

lemma ev_pt (hx : S.On x) (hz : s x = (z : ℂ)) :
    (Sp.map (S.ev x hx)).pt (Sp.pt s) = S.planeOrd z := by
  rw [Sp.map_pt, Sp.toRingHom_pt, S.comp_ev hx (S.on_complex z) s hz]
  rfl

def planeLine : C(S.base.plane, S.C.S.pt ℂ) :=
  ⟨fun z => S.C.ord.pt (S.planeOrd z), S.C.ord.continuous_pt.comp S.planeOrd.continuous⟩

lemma planeLine_apply (z) : S.planeLine z = S.C.ord.pt (S.planeOrd z) := rfl

lemma planeLine_hom (z) : (S.planeLine z).hom = S.place (z : ℂ) :=
  S.ev_ord _ (S.on_complex z)

lemma place_pt (hz : s x = (z : ℂ)) :
    (S.place x).pt (Sp.pt s) = S.planeLine z := by
  ext
  rw [Scheme.pt.hom_pt, Sp.hom_pt, S.map_place, hz, planeLine_hom]

lemma isOpenEmbedding_planeLine : Topology.IsOpenEmbedding S.planeLine :=
  S.C.ord.isOpenEmbedding_pt.comp S.planeOrd.isOpenEmbedding

lemma At.qLine {S : Stage} {c : S.Chart} {z : S.base.plane} {t : ℂ}
    (h : S.At c (z : ℂ) t) :
    c.inc.pt (Sp.qLine t) = S.planeLine z := by
  apply Scheme.pt.ext
  rw [planeLine_hom]
  exact h

end OAI.NumberTheory.Transcendence.MumfordTate.M.Stage
