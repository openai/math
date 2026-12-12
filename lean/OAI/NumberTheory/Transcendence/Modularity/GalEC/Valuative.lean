module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Tate
import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise
import OAI.NumberTheory.Transcendence.Modularity.EC.Rigidity
import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelAdmissible

/-!
# Elliptic specialization of prime-to-q torsion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open Function TateModule

variable {R S : Type} [CommRing R] [CommRing S] (E : EC R) (n : ℕ)

lemma torMap_injective {i : R →+* S} (hi : Injective i) :
    Injective (torMap n (E.mapPt i)) :=
  fun _ _ h => Subtype.ext <| Pt.map_injective hi (congrArg Subtype.val h)

lemma torMap_bijective_of_mapPt {i : R →+* S} (hi : Bijective (E.mapPt i)) :
    Bijective (torMap n (E.mapPt i)) := by
  constructor
  · exact fun _ _ h => Subtype.ext <| hi.injective (congrArg Subtype.val h)
  · intro x
    obtain ⟨P,h⟩ := hi.surjective x
    have ht : n • P = 0 := hi.injective (by
      rw [map_nsmul,h,map_zero]
      exact x.property)
    exact ⟨⟨P,ht⟩, Subtype.ext h⟩

lemma torMap_injective_local [IsLocalRing R] [IsLocalRing S]
    (i : R →+* S) [IsLocalHom i] (hu : IsUnit (n : R)) :
    Injective (torMap n (E.mapPt i)) :=
  fun x y h => Subtype.ext <| Pt.eq_of_nsmul_local _ _ i hu
    ((mem_torsion ..).mp x.property |>.trans ((mem_torsion ..).mp y.property).symm)
    (congrArg Subtype.val h)

variable [IsDomain R] [ValuationRing R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

open AlgebraicGeometry in
lemma mapPt_bijective_valuation :
    Bijective (E.mapPt (algebraMap R K)) := by
  refine ⟨Pt.map_injective (IsFractionRing.injective R K), fun Q => ?_⟩
  obtain ⟨z,hz,h⟩ := (E.scheme.π.existsUnique_val (Sp.pt (RingHom.id R))
    (E.lift _ Q) (by rw [π_lift, Sp.pt_map, RingHom.comp_id])).exists
  obtain ⟨P,rfl⟩ := E.lift_surj _ z hz
  rw [map_lift] at h
  exact ⟨P, E.lift_injective _ h⟩

lemma mapToTate_bijective_valuation (p : ℕ) [Fact p.Prime] {F}
    (h : E.map (algebraMap R K) = F) :
    Bijective (E.mapToTate p (algebraMap R K) h) := by
  subst F
  exact induced_bijective_of_torMap (f := E.mapPt _) fun _ =>
    torMap_bijective_of_mapPt _ _ (mapPt_bijective_valuation ..)

end OAI.NumberTheory.Transcendence.Modularity.EC
