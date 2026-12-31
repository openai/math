module

import Mathlib.FieldTheory.Galois.Infinite
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Exact.Diagnostics
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Families
public import OAI.NumberTheory.Langlands.Compatibility
import OAI.NumberTheory.Langlands.FamilyStatement
public import OAI.NumberTheory.Langlands.WD.EndOp
import OAI.NumberTheory.Langlands.WD.MapFiltration
import OAI.NumberTheory.Langlands.WD.Endpoints
import OAI.NumberTheory.Langlands.FRep.ScalarOp

/-!
# Polynomial tests (two:d:tests)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Exact

open _root_.Polynomial FRep

section
variable {k l G : Type} [Field k] [CharZero k] [Field l] [CharZero l]
    [Group G] [TopologicalSpace G] [WeilDegree G]
    (D : WD k G) {D' : WD l G} {f : k →+* l}

/-- Endpoints, also on dual pairs, also dual operations (so transposes at g⁻¹). -/
def probe (ker dual transpose : Bool) : FRep k G :=
  let X := if dual then D.dual else D
  let Y := if ker then X.ker else X.coinv
  if transpose then Y.dual else Y

private theorem probe_map (h : (D.map f).Iso D') (k d t : Bool) :
    ((probe D k d t).map f).Iso (probe D' k d t) := by
  have hk := (D.map_ker f).trans h.ker
  have hc := (D.map_coinv f).trans h.coinv
  have du {X Y} (g : (FRep.map X f).Iso (Y : FRep l G)) :
      (X.dual.map f).Iso Y.dual :=
    (X.map_dual_iso f).trans g.dual
  have g : ((probe D k d false).map f).Iso (probe D' k d false) := by
    cases d <;> cases k
    · exact hc
    · exact hk
    · exact (D.coinv_dual.map f).trans ((du hk).trans D'.coinv_dual.symm)
    · exact (D.ker_dual.map f).trans ((du hc).trans D'.ker_dual.symm)
  cases t
  · exact g
  · exact du g

end


local notation "Q" => AlgClosure ℚ

private theorem lift_poly (E : IntermediateField ℚ Q)
    {L : Type} [Field L] (j : Q →+* L) (p : Q[X])
    (h : ∀ σ : Gal(Q/ℚ), σ ∈ E.fixingSubgroup →
      p.map (j.comp σ.toRingEquiv.toRingHom) = p.map j) :
    p ∈ lifts (algebraMap E Q) := by
  rw [lifts_iff_coeff_lifts]
  intro n
  refine ⟨⟨_,?_⟩, rfl⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup E]
  rintro ⟨σ,hσ⟩
  have := congrArg (coeff · n) (h σ hσ)
  rw [coeff_map,coeff_map,RingHom.comp_apply] at this
  exact j.injective this

structure PolynomialTests [PeriodRings] [LocalWDData] : Prop where
  result {F : Type} [Field F] [NumberField F] (a : TraceMember F)
    (E : IntermediateField ℚ Q) :
    a.X.Geometric → a.X.TraceField a.ι E →
    ∀ (v : FinPlace F) (g : LocalWeil v.Comp) (k d t : Bool),
    ∃ (cp mp : E[X]) (answer : Q[X] → ℕ × ℕ),
      ∀ b : TraceMember F, a.Agrees b →
        let T := (probe (b.X.wd v) k d t).ρ g
        let j := b.ι.comp (algebraMap E Q)
        T.charpoly = cp.map j ∧ minpoly _ T = mp.map j ∧ ∀ p, tests T (p.map b.ι) = answer p


theorem polynomialTests [PeriodRings] [LocalWDData] [CompanionsCompatibility]
    (h : ExactLocalCompatibilityPlus) :
    PolynomialTests where
  result {F _ _} a E geo field v g k d t := by
    obtain ⟨E',_,c⟩ := h.comparison.main a geo
    obtain ⟨X,m⟩ := Family.shared c v
    let T := (probe X k d t).ρ g
    have q {b} (e : a.Agrees b) : Compare T ((probe (b.X.wd v) k d t).ρ g) b.ι :=
      compare _ (probe_map _ (m e) k d t) g
    have r (σ : Gal(Q/ℚ)) (hσ : σ ∈ E.fixingSubgroup) :
        Compare T ((probe (a.X.wd v) k d t).ρ g) (a.ι.comp σ.toRingEquiv.toRingHom) := by
      refine q (b := { a with ι := a.ι.comp σ.toRingEquiv.toRingHom }) ?_
      unfold TraceMember.Agrees SameTrace
      filter_upwards [field] with v hv
      obtain ⟨x,hx,e⟩ := hv
      refine ⟨x,e,?_⟩
      change _ = a.ι (σ x)
      rw [(E.mem_fixingSubgroup_iff σ).mp hσ x hx]
      exact e
    obtain ⟨cp,hp⟩ := lift_poly E a.ι T.charpoly fun σ hσ =>
      (r σ hσ).charpoly.symm.trans (q c.self).charpoly
    obtain ⟨mp,hm⟩ := lift_poly E a.ι (minpoly _ T) fun σ hσ =>
      (r σ hσ).minpoly.symm.trans (q c.self).minpoly
    refine ⟨cp,mp,tests T,?_⟩
    intro b e
    dsimp only
    change cp.map _ = _ at hp
    change mp.map _ = _ at hm
    rw [← Polynomial.map_map, ← Polynomial.map_map, hp, hm]
    exact ⟨(q e).charpoly,(q e).minpoly,(q e).tests_eq⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Exact
