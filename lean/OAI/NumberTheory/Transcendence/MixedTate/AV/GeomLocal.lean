module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Sections
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-!
# Geometry of extensions via local trivializations
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.Extension

variable {S : Scheme.{0}} {G H K : AGp S} {i : G ⟶ H} {p : H ⟶ K}
  [IsLocallyNoetherian S] (h : Extension i p)
include h

lemma local_property (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P]
    [P.IsStableUnderBaseChange] (hG : P G.alg.π) : P p.alg.hom := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
  intro x
  obtain ⟨U,hx,σ,w⟩ := h.exists_section x
  refine ⟨U,hx,?_⟩
  suffices P (p.alg.openSub _ U le_rfl).hom by
    rwa [SFT.Hom.openSub_hom, Scheme.Hom.resLE_eq_morphismRestrict] at this
  rw [← h.chartIso_fst w, SFT.comp_hom, P.cancel_left_of_respectsIso]
  exact P.of_isPullback (SFT.prod_pb ..).flip hG

lemma smooth (hG : Smooth G.alg.π) : Smooth p.alg.hom := by
  let : IsZariskiLocalAtTarget (@Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (@Smooth.{0}) (Q := RingHom.Smooth)
  exact h.local_property @Smooth hG

lemma affineHom (hG : IsAffineHom G.alg.π) : IsAffineHom p.alg.hom := by
  let : IsZariskiLocalAtTarget (@IsAffineHom.{0}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
  exact h.local_property @IsAffineHom hG

lemma geomConnected (hG : GeometricallyConnected G.alg.π) :
    GeometricallyConnected p.alg.hom := by
  have : IsZariskiLocalAtTarget @GeometricallyConnected := by
    rw [GeometricallyConnected.eq_geometrically]
    infer_instance
  exact h.local_property @GeometricallyConnected hG

lemma total_good (hG : G.Good) (hK : K.Good) : H.Good := by
  have := h.smooth hG.smooth
  have := h.geomConnected hG.geo
  have := hK.smooth
  have := hK.geo
  constructor
  · rw [← p.alg.over]
    infer_instance
  · rw [← p.alg.over]
    exact GeometricallyConnected.comp _ _

lemma total_qp [IsAffine S] (hG : IsAffine G.alg.X) (hK : IsQuasiProjective K.alg.π) :
    IsQuasiProjective H.alg.π := by
  have := h.affineHom (by infer_instance)
  obtain ⟨L,hL⟩ := IsQuasiProjective.exists_isAmple K.alg.π
  exact (hL.pull_affine p.alg.hom).isQuasiProjective H.alg.π

end OAI.NumberTheory.Transcendence.AGp.Extension
