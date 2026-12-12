module

public import OAI.Yamabe.Dirac.CliffordIndexDef
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Monopole.SpinAxes
public import OAI.Yamabe.Manifolds.Bundle.Combined
public import OAI.Yamabe.Index.CircleFixedSymbol
public import OAI.Yamabe.Index.SplitNormalization
public import OAI.Yamabe.Clutching.CanonicalBundle
import OAI.Yamabe.Clutching.HemisphereCharts
import OAI.Yamabe.Clutching.NormalizedTransition
import OAI.Yamabe.Monopole.SpinOriented
import OAI.Yamabe.Manifolds.Solder.OrientationRegularity
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.RoundSphere.ChartOrientation
import OAI.Yamabe.Dirac.CliffordIndex
import OAI.Yamabe.Index.ModelIndex
import OAI.Yamabe.Index.TrilinearSymbol
import OAI.Yamabe.Dirac.SymbolClutching
import OAI.Yamabe.Index.RoundSymbol
import OAI.Yamabe.Gauge.DiracRepresentation
import OAI.Yamabe.Index.SymbolIntertwiners
import OAI.Yamabe.Index.RoundModel
import OAI.Yamabe.Index.ChargeAdditivity
import OAI.Yamabe.Index.ChargeRelations

/-!
The full and circle-fixed index formulas for canonical clutching bundles on the standard
four-sphere.
-/

namespace OAI

public section

namespace Yamabe.Index.ChargeFormula

open Manifolds Monopole Dirac Gauge RoundSphere Clutching
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
  {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {P : Bundle X SO4}

private noncomputable def value (sp : RoundGeometry P) (r : SymbolData E F) (k : Charges) : ℤ :=
  r.index (X := X) (sp.canonical k) sp.solderForm

/-- Direct sums and equivalences between clutching models give relations
among the scalar, anti-self-dual, spinor and trilinear indices. -/
private theorem relations (sp : RoundGeometry P) :
    Relations (value sp scalarSymbol 0) (value sp asdSymbol.flip)
      (value sp spinorCliffordPair) (value sp trilinearSymbol) := by
  have ht := trilinearSymbol.has sp
  have hs := scalarSymbol.has sp 0
  refine {
    scalar := scalar_index sp
    untwisted := matter_index_zero_charge sp
    rotate := fun k l => BlockRotation.additivity sp trilinearSymbol k l
    triple := ?_
    anchor := ?_
    matter := ?_
    asd := ?_
  }
  · exact fun k p => (ht k).eq_of_test (ht _) (triPerm k p)
  · exact (ht _).eq_of_test ((hs.prod hs).prod (hs.prod hs)) triAnchor
  · intro k
    have hm := spinorCliffordPair.has sp k
    have hx := ht ![k 0, k 1, k 1]
    have hl := (hm.prod hm).prod (ht ![k 0, 0, 0])
    have hr := ((hx.prod hx).prod (hx.prod hx)).prod ((ht k).prod (ht k))
    exact hl.eq_of_test hr (matterExchange k)
  · intro k
    have hl := (asdSymbol.flip.has sp k).prod (hs.prod hs)
    have hz := fun i => ht ![-1, k i, k i]
    have hr := ((hz 0).prod (hz 1)).prod (hz 2)
    exact hl.eq_of_test hr (asdExchange k)

@[expose] noncomputable def fixedSlope (k : Node → ℝ) : ℝ :=
  4 * (k (some 0) + k (some 1) + k (some 2))

theorem formula (sp : RoundGeometry P) (k : Fin 3 → ℤ) :
    (fullSymbol.index (sp.canonical k) sp.solderForm : ℝ) = -10 + fullSlope (ofTriple k) ∧
    (fixedSymbol.index (sp.canonical k) sp.solderForm : ℝ) = -10 + fixedSlope (ofTriple k) := by
  have hB := sp.canonical_good k
  have hθ : (sp.canonical k).rotationBundle.SmoothSolder ⊤ sp.solderForm := by rw [sp.canonical_rot]; exact sp.smoothSolder
  unfold fullSymbol fixedSymbol
  rw [asdSymbol.index_prod spinorCliffordPair hB hθ, asdSymbol.index_prod trilinearSymbol hB hθ,
    ← neg_neg (asdSymbol.index ..), ← asdSymbol.symbolIndex_flip hB hθ]
  have ha := (relations sp).asd_neg k
  have hm := (relations sp).mat k
  have ht := (relations sp).tri k
  unfold value at ha hm ht
  rw [ha, hm, ht]
  push_cast
  simp only [fullSlope, fixedSlope, ofTriple_some]
  constructor <;> ring

open Classification in
theorem charge_canonicalBundle (sp : RoundGeometry P) (k : Fin 3 → ℤ) :
    charge sp.solderForm.orient (sp.canonical k).adjointGaugeBundle = ofTriple k := by
  have h : HasClutchDegrees (radialChart sp) sp.spinBundle (sp.canonical k) k :=
    ⟨_, rfl, HasTransition.push (gauge_presented sp k) GaugeGroup.proj⟩
  exact h.charge_eq ⟨Solder.Regular.orient sp.smoothSolder, sp.pos_pos⟩ (sp.canonical_good k)

end Yamabe.Index.ChargeFormula

end

end OAI
