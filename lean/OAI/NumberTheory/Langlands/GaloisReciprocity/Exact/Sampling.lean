module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Exact.Samples
public import OAI.NumberTheory.Langlands.TraceAPI
public import OAI.NumberTheory.Langlands.ModelsAPI
import OAI.NumberTheory.Langlands.FRep.RootsMap
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import Mathlib.FieldTheory.Galois.Infinite
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.RootBound

/-!
# Traces: sparse test and coefficient field
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Exact

open WeightMonodromy

open FRep

theorem sampleComparison [PeriodRings] [LocalWDData] [RecognitionTheorem]
    (h : Positions) : SampleComparison := by
  constructor
  intro F _ _ a b d E β ref same
  have ok := a.ok.tate d
  have ok' := b.ok.tate d
  have recg := ref.elim (RecognitionTheorem.arithmetic ok) (RecognitionTheorem.sparse ok)
  have pair := RecognitionTheorem.compare ok ok' recg same
  apply h.compare
  · exact ⟨d,E,β,recg.arithmeticBound ok.finitelyRamified⟩
  · exact (sameTrace_tate_iff d).mp (pair.sameTrace ok.finitelyRamified ok'.finitelyRamified)


open _root_.Polynomial _root_.Filter
local notation "Q" => AlgClosure ℚ


/-- Allow even fields containing just the good polynomials
in the effective twist statement (and not necessarily given all WD
polynomials). -/
theorem Positions.field [PeriodRings] [LocalWDData] (h : Positions)
    {F : Type} [Field F] [NumberField F] (a : TraceMember F) (geo : a.X.Geometric)
    (E : IntermediateField ℚ Q)
    (good : ∀ v, a.X.Good v → ∀ i, ∃ x ∈ E, a.ι x = (a.X.charpoly v.aFrob).coeff i) :
    a.X.PolynomialsOver a.ι E := by
  refine ⟨good, ?_⟩
  have fld : a.X.TraceField a.ι E := by
    filter_upwards [degreeOne_le_cofinite a.ok.finitelyRamified.eventually_good] with v hv
    have t := a.X.coeff_euler_one v.aFrob
    rw [euler, coeff_reverse] at t
    obtain ⟨x,hx,e⟩ := good v hv _
    exact ⟨-x, E.neg_mem hx, (by rw [map_neg,e,t,neg_neg]; rfl)⟩
  intro v g i
  let z := ((a.X.wd v).r.charpoly g).coeff i
  have k (σ : Gal(Q/ℚ)) (hσ : σ ∈ E.fixingSubgroup) :
      ∃ x, a.ι x = z ∧ σ x = x := by
    let b := { a with ι := a.ι.comp σ.toRingEquiv.toRingHom }
    have agree : a.Agrees b := by
      unfold TraceMember.Agrees SameTrace
      filter_upwards [fld] with v hv
      obtain ⟨x,hx,m⟩ := hv
      refine ⟨x,m,?_⟩
      change _ = a.ι (σ x)
      rw [(E.mem_fixingSubgroup_iff σ).mp hσ x hx]
      exact m
    obtain ⟨M,_,u,w⟩ := h.compare a b (h.arithmetic _ geo) agree v
    let x := (M.r.charpoly g).coeff i
    have e : a.ι x = z := by
      unfold x z
      rw [← coeff_map, ← M.r.charpoly_map]
      exact congrArg (coeff · i) (congrFun u.iso.r.charpoly g)
    refine ⟨x,e,a.ι.injective (?_ : b.ι x = _)⟩
    rw [e]
    unfold x
    rw [← coeff_map, ← M.r.charpoly_map]
    exact congrArg (coeff · i) (congrFun w.iso.r.charpoly g)
  obtain ⟨x,e,_⟩ := k 1 E.fixingSubgroup.one_mem
  refine ⟨x,?_,e⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup E]
  rintro ⟨σ,hσ⟩
  obtain ⟨y,d,f⟩ := k σ hσ
  exact (a.ι.injective (d.trans e.symm)) ▸ f

end OAI.NumberTheory.Langlands.GaloisReciprocity.Exact
