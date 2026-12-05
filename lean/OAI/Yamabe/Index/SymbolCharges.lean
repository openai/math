module

public import OAI.Yamabe.Gauge.DiracRepresentation
public import OAI.Yamabe.Index.TrilinearSymbol
public import OAI.Yamabe.Dirac.CliffordIndexDef
public import OAI.Yamabe.RoundSphere.Spherical
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Monopole.SpinAxes
public import OAI.Yamabe.Manifolds.Bundle.Combined
import OAI.Yamabe.RoundSphere.RoundExistence
import OAI.Yamabe.Dirac.CliffordIndex
import OAI.Yamabe.Index.ModelIndex
import OAI.Yamabe.Dirac.SymbolClutching
import OAI.Yamabe.Index.RoundSymbol
import OAI.Yamabe.Index.SymbolIntertwiners
import OAI.Yamabe.Index.RoundModel
import OAI.Yamabe.Index.ChargeAdditivity
import OAI.Yamabe.Clutching.Classification
import OAI.Yamabe.Index.EllipticSymbol
import OAI.Yamabe.Elliptic.AdjointDef
import OAI.Yamabe.Elliptic.SmoothKernel
import OAI.Yamabe.Sobolev.Domain
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.Yamabe.Index.SymbolInvariance
import OAI.Yamabe.Manifolds.IsGram.Orientation
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Index.ChargeRelations

namespace OAI

/-!
# Index formulae on a smooth S⁴

For the full and fixed Dirac symbols.

1. Work on an explicit round sphere and vary the bundle in canonical models,
   indexed by three integral charges. Derive relations among indices from
   representation identities, rotation and base calculations.
2. Solve using Arithmetic.
3. Return to an arbitrary good bundle over a spherical manifold.
   Obtain a round solder related positively to the given one; interpolate
   symbols to move to it without changing index.
   Then classify the bundle.
-/

public section

namespace Yamabe.Index.ChargeFormula

open Manifolds Monopole Dirac Gauge RoundSphere Clutching
open scoped Yamabe.NormedInstances

set_option autoImplicit false
set_option maxSynthPendingDepth 8

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
  {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : Bundle X SpinGaugeGroup} {θ : Solder X E4}

noncomputable abbrev fixedSymbol := asdSymbol.prod trilinearSymbol

section Canonical

variable {P : Bundle X SO4}

private noncomputable def value (sp : RoundGeometry P) (r : SymbolData E F) (k : Charges) : ℤ :=
  r.index (X := X) (sp.canonical k) sp.solderForm

/-- Realize the bundle indices by the clutch models. Then identities composed out
of direct sums and equivalences of clutch models give relations between indices. -/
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

end Canonical

section Transport

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] in
private theorem hinv {P : Bundle X SO4} (h : P.SmoothSolder ⊤ θ) (x : X) :
    (θ x).IsInvertible :=
  (h x).2.self_of_nhdsWithin (Set.mem_insert ..)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] in
private theorem hgram {P : Bundle X SO4} (sp : RoundGeometry P) (x : X) :
    IsGram (sp.g x) :=
  (IsGram.std _).pull (hinv sp.smoothSolder x).injective

open ContinuousLinearMap in
omit [MeasurableSpace X] [BorelSpace X] in
/-- Moving to round and to a canonical model does not affect the index. -/
private theorem ind_eq_value
    (hB : B.Regular ⊤) (hθ : B.rotationBundle.SmoothSolder ⊤ θ)
    (sp : RoundGeometry B.rotationBundle)
    (hv : θ.vary sp.g = sp.solderForm)
    {k : Charges} {g : X → SpinGaugeGroup}
    (hg : B.Gauge (sp.canonical k) ⊤ g)
    (r : SymbolData E F) :
    r.index B θ = value sp r k := by
  calc
    _ = r.index B sp.solderForm := ?_
    _ = value sp r k := r.index_eq_of_iso hB (sp.canonical_good k) sp.smoothSolder
        (by rw [sp.canonical_rot]; exact sp.smoothSolder) hg.1 hg.2

  -- Interpolate symbols: solder covector conversions related positively,
  -- hence their linear interpolation is fiberwise invertible.
  have he := r.ellSym hB hθ
  apply he.symbolIndex_line (r.ellSym hB sp.smoothSolder)
  intro t ht x ξ hξ

  -- Blend the coframes' inverse maps. Pulling ξ across the blend is
  -- pulling some nonzero η across the initial one.
  let a := (1 - t) • (θ x).inverse + t • (sp.solderForm x).inverse
  have ha := θ.mix_vary_inverse_isInvertible (hinv hθ x) (hgram sp x) ht
  rw [hv] at ha
  let η := ξ ∘L a ∘L θ x
  have hn : η ≠ 0 := by
    intro z
    apply hξ
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := ha.surjective v
    obtain ⟨u, rfl⟩ := (hinv hθ x).surjective w
    show η u = 0
    rw [z]
    rfl
  have e : η ∘L (θ x).inverse = ξ ∘L a := by
    refine ContinuousLinearMap.ext fun v => ?_
    exact congrArg (ξ ∘L a) ((hinv hθ x).self_apply_inverse v)

  suffices (fun v => (1 - t) • r.principalSymbol θ x ξ v + t • r.principalSymbol sp.solderForm x ξ v) = r.principalSymbol θ x η from
    this.symm ▸ he.bij x η hn
  funext v
  simp only [CliffordAction.principalSymbol, principalSymbol, e, a, comp_add, comp_smul, map_add, map_smul,
    add_apply, smul_apply]

end Transport

/-- Total and fixed symbols, corresponding to full matter and to
its trilinear summand respectively. -/
theorem formula (hs : DiffeomorphicSphere X)
    (hB : B.Regular ⊤) (hθ : B.rotationBundle.SmoothSolder ⊤ θ) :
    let k := charge θ.orient B.adjointGaugeBundle
    (fullSymbol.index B θ : ℝ) =
        -10 - 2 * k (some 0) - 12 * k (some 1) + 4 * k (some 2) ∧
      (fixedSymbol.index B θ : ℝ) =
        -10 + 4 * (k (some 0) + k (some 1) + k (some 2)) := by
  have hP : B.rotationBundle.Regular ⊤ := hB.push SpinGaugeGroup.rot
  obtain ⟨sp, hv⟩ := hs.roundGeometry hP hθ
  have ho : sp.solderForm.orient = θ.orient := by
    rw [← hv]
    funext x
    exact θ.orient_vary (hinv hθ x) (hgram sp x)

  obtain ⟨n, hn⟩ := chargeLattice_iff.mp (hs.charge_grid hP hθ rfl hB rfl)
  obtain ⟨g, hg⟩ := sp.gauge_canonical ho hB rfl hn
  have ch (i : Fin 3) : charge θ.orient B.adjointGaugeBundle (some i) = n i :=
    congrFun hn (some i)

  have asd : asdSymbol.index B θ = -value sp asdSymbol.flip n := by
    rw [← ind_eq_value hB hθ sp hv hg asdSymbol.flip, asdSymbol.symbolIndex_flip hB hθ, neg_neg]
  dsimp only
  unfold fullSymbol fixedSymbol
  rw [asdSymbol.index_prod spinorCliffordPair hB hθ, asdSymbol.index_prod trilinearSymbol hB hθ,
      asd, ind_eq_value hB hθ sp hv hg spinorCliffordPair, ind_eq_value hB hθ sp hv hg trilinearSymbol]
  exact (relations sp).total n (ch 0) (ch 1) (ch 2)

end Yamabe.Index.ChargeFormula

end

end OAI
