module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ValuationFrame
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Integrality
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Base.Frame

/-!
# Properties of the MonskyWashnitzer base frame

Applies the weak-completion formalism, including for bases involving
an algebraic union over the complete DVR.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

open Function

namespace RankOne

variable {O : Type} [CommRing O] {p : ℕ}

lemma hausdorff (h : RankOne O p) : IsHausdorff (powerIdeal p O) O := by
  have := h.domain
  rw [ModPower.hausdorff_iff]
  intro x y eq
  by_contra ne
  obtain ⟨n,hd⟩ := h.exists_dvd_pow (sub_ne_zero.mpr ne) h.nonunit
  have hw := dvd_trans ((ModPower.mk_eq_mk p).mp (eq (n+1))) hd
  rw [pow_succ] at hw
  exact h.nonunit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left (pow_ne_zero n h.nz)).mp
    (by simpa only [mul_one])))

end RankOne

namespace Base

variable (B : Base)

lemma rankOne : RankOne B.O B.p where
  domain := inferInstance
  valuation := inferInstance
  nz := B.p_ne_zero
  nonunit := B.p_mem
  exists_dvd_pow := Base.exists_dvd_pow

lemma benign : B.frame.Benign :=
  Or.inr ⟨B.rankOne, fun _ => by
    exact RingHom.IsIntegral.tower_top B.ι.rangeRestrict _ B.integral⟩

lemma hausdorff : IsHausdorff (powerIdeal B.p B.O) B.O :=
  B.rankOne.hausdorff

lemma sealed : B.frame.Sealed := by
  rw [Frame.Sealed, frame_S, RingHom.id_comp, RingHom.range_eq_map]
  have : IsAdicComplete (powerIdeal B.p B.Λ) B.Λ := B.complete
  exact (WeaklyComplete.of_adicComplete B.p ⊤).of_integral B.ι B.integral B.hausdorff

lemma frame_scalars_bijective : Bijective (B.frame.scalars (.id B.O)) :=
  B.sealed.scalars_bijective

namespace Map

variable {B} {B' : Base} (f : B.Map B')

lemma tight : f.compatible.Tight where
  p_eq := f.p_eq
  full := _root_.id
  finite h := by
    have e : (f.compatible.onCoeff h).comp B.ι.rangeRestrict =
        B'.ι.rangeRestrict.comp f.onΛ := by
      ext x
      exact f.commι_apply x
    exact RingHom.Finite.of_comp_finite (e ▸
      (RingHom.Finite.of_surjective _ B'.ι.rangeRestrict_surjective).comp f.finite)

lemma stable (s : Stability) : f.compatible.Stable :=
  s.large _ B.benign B'.benign f.tight B.frame_not_full B.sealed f.onO_injective

lemma stable_unloc (s : Stability) : f.compatible.unloc.Stable :=
  s.large _ B.benign.unloc B'.benign.unloc f.tight.unloc B.frame_not_full B.sealed.unloc
    f.onO_injective

lemma stable_completed (s : Stability) (h : f.onO.Finite) :
    f.compatible.completed.Stable :=
  s.finite _ B.benign.completed (f.compatible.tight_completed f.p_eq) h

end Map
end Base
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
