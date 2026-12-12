module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.SnPair
public import OAI.NumberTheory.Transcendence.Geo.Point.Density
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point

/-! # Schematic density of the open interior -/

public section
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry
open scoped nonZeroDivisors
open Scheme.IdealSheafData

variable {X U : Scheme}

/-- An open containing the complement of effective Cartier divisors is
schematically dense. Check on the total quotient ring at each point. -/
lemma IsSchemeTheoreticallyDominant.of_cartier (j : U ⟶ X) [IsOpenImmersion j]
    {ι : Type*} (D : ι → X.IdealSheafData) (hD : ∀ i, (D i).IsCartier)
    (h : ∀ x, (∀ i, x ∉ (D i).support) → x ∈ Set.range j) :
    IsSchemeTheoreticallyDominant j := by
  constructor
  refine ext_stalk fun x => ?_
  rw [stalk_bot]
  let q := (X.ptOs x).map (algebraMap (X.Os x) (FractionRing (X.Os x)))
  have hq (i : ι) : (D i).comap q.hom = ⊤ := by
    obtain ⟨a, ha, e⟩ := (hD i).exists_stalk x
    rw [← ideal_eval, eval_map, eval_ptOs, e, Ideal.map_span, Set.image_singleton,
      ← Sp.ideal_top]
    congr 1
    exact Ideal.span_singleton_eq_top.mpr
      (IsLocalization.map_units _ (⟨a, ha⟩ : (X.Os x)⁰))
  have r : Set.range q.hom ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    refine h _ fun i => ?_
    have : z ∉ ((D i).comap q.hom).support := by rw [hq, support_top]; exact id
    rw [support_comap] at this
    exact this
  have e : j.ker.eval q = ⊥ := by
    rw [eval_eq_bot_iff, ← IsOpenImmersion.lift_fac j q.hom r]
    exact Scheme.Hom.le_ker_comp _ _
  rwa [eval_map, eval_ptOs, Ideal.map_eq_bot_iff_of_injective (IsFractionRing.injective _ _)] at e

end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.SnPair

variable {S : Scheme} {X Y : SnPair S}

instance (X : SnPair S) : IsSchemeTheoreticallyDominant X.j.hom :=
  .of_cartier _ X.D X.snc.isCartier (fun x => (X.range x).mpr)

lemma Hom.ext_U {f g : X ⟶ Y} (h : f.U = g.U) : f = g :=
  Hom.ext <| SFT.Hom.ext <| IsSchemeTheoreticallyDominant.ext Y.bar.π
    (f.bar.over.trans g.bar.over.symm) X.j.hom (by rw [← f.comm_hom, ← g.comm_hom, h])

instance : (openF S).Faithful := ⟨fun h => Hom.ext_U h⟩

end OAI.NumberTheory.Transcendence.SnPair
