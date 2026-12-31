module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.HasseWeil
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Realization
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Last
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Ordinary
public import OAI.NumberTheory.Langlands.RankOne
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Rebase
import OAI.NumberTheory.Langlands.EulerData.Algebra
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RankOne
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Detailed
import OAI.NumberTheory.Langlands.GaloisReciprocity.Dictionary
import OAI.NumberTheory.Langlands.GaloisReciprocity.Final.PureClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reciprocity
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra.EnoughSpectraClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Genuine
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Special
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Fiber
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Pieces
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Identify
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spine
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall.EtaleClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Assembly
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Frobenius
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.AlgebraicGeometry.Langlands.Betti.AssemblyClosure

/-!
# Endpoint of P8 Hasse theory
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open AlgebraicGeometry.Langlands FundamentalCurve GlobalLanglandsGroup HeckeLFunctions

open scoped Period.Canonical LocalWD.Canonical
open EtaleTheory _root_.NumberField _root_.Filter

attribute [local instance]
  etaleCohomology Actual.finiteDimensionality decomposition
attribute [local instance]
  Actual.globalGeometric Actual.globalPure Actual.globalTrace Actual.geometricBC
  concrete
  Spine.properBC Spine.wheelLaws RAdic.existsLaws
  Spine.affineSpreadLaw Spine.spreadProper
  Spine.lefschetzAPI Spine.concert Spine.testChartAPI Spine.cartierAPI
  Var.semilinearLefschetz Fall.comparison

public theorem testDescentActual : TestDescent := by
  exact testDescent

local instance : Gates where
  diag h := h.etale_diag
  probe z := by
    obtain ⟨p,rfl⟩ := Site.loc_surjective etale _ z
    obtain ⟨t⟩ := (Site.probe_point p.probe).1
    exact ⟨p.probe, p.x, _, (p.loc_eq t).symm⟩

private theorem fibers :
    FiberLaws := by
  apply fiberLaws
  apply semiPair
  · intro Ω _ _ ℓ _ _ X i p n _ _ hp
    exact congrArg ModuleCat.Hom.hom (Var.map_power ℓ i p n hp)
  · intro K _ _ ℓ _ T h
    exact h.exists_marking (Spine.geoAPI K).toGeometry (DR.API.resolutions K)

attribute [local instance]
  EnoughSpectra.proved spine backbone reciprocitySpine glossaryInput
  uniqueness finiteTransfer Closure.weakRec

private theorem tower :
    ∃ (B : Base) (_ : B.Valid) (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B), T.Valid := by
  have := coreAll.1
  have := coreAll.2.1
  obtain ⟨B,_⟩ := HaveBase.valid
  exact ⟨B, inferInstance, HaveTower.valid B⟩

variable {F E : Type} [Field F] [NumberField F] [Field E]
  {p : ℕ} [Fact p.Prime]

public theorem unique (A B : Isobar F)
    (h : ∀ᶠ v in cofinite, A.satake v = B.satake v) :
    A = B := by
  exact Uniqueness.unique A B h

public theorem addenda (L : System F E) (σ : E →+* ℂ) (m : ℕ) (ι : QpBar p ≃+* ℂ) :
    L.Addenda σ m ι := by
  obtain ⟨_, _, T, _⟩ := tower
  let := Final.parameterRH T
  exact System.addenda T.K

/-- P8 cor:hasse-zeta, and supplements. -/
public theorem zeta (L : CoeffSystem F E) (σ : E →+* ℂ)
    (d : ℕ) (hd : L.PureDimension d) (ι : QpBar p ≃+* ℂ) :
    L.ZetaClaim σ d ι ∧ L.Final σ d ι := by
  obtain ⟨_, _, T, _⟩ := tower
  let := Final.parameterRH T
  have h : L.LocalResult σ d := by
    apply CoeffSystem.localResult fibers
    intro v M
    apply CoeffSystem.specialFormula testDescentActual hd M
    intro ℓ _ _ m X Y Z a b p
    exact Fall.Comparison.specialize a b p ℓ m
  have cof := cofinite_good L σ
  refine ⟨CoeffSystem.zetaClaim T.K h cof, CoeffSystem.final_claim T.K h cof ?_⟩
  intro A v g
  have b := (IsobarSatake.iff_unramified _ _).mpr g
  exact ⟨b, g.eulerRoots_frob.trans (IsobarSatake.satake _ _ b).symm⟩

open Constant

public theorem ordinary (X : Var F) (d : ℕ) (hd : AG.PureDim X.obj.left d)
    (Y : Var (𝓞 F)) (b : Y.BaseOver (algebraMap (𝓞 F) F) X)
    (ι : QpBar p ≃+* ℂ) :
    Zeta X Y d ι := by
  let := deRhamHodgeTrace
  exact Constant.ordinary (fun m => (hasseTheorem _ inc m ι).toHasseWeil)
    (zeta _ _ _ (pure X hd) _).1 b

open Betti _root_.CategoryTheory AG Space

public theorem bettiNumber (X : Var F) (m : ℕ)
    (ι : QpBar p ≃+* ℂ) (η : F →+* ℂ) :
    ((Constant.coeff X).system.rep inc m ι).dim = Module.finrank ℂ (B.H X η m) := by
  let := (ι.toRingHom.comp (algebraMap ℚ_[p] (QpBar p))).toAlgebra
  let := η.toAlgebra
  let r : AlgClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  let Y := B.fiber X η
  let b : X.BaseOver η Y := ⟨_, pb.isPullback ..⟩
  obtain ⟨e,-⟩ := b.identify p m r.toRingHom (RingHom.ext (r.commutes))
  obtain ⟨w⟩ : Nonempty (Mu.Wheel (spec ℂ) p) := Mu.Wheel.nonempty (NeZero.ne _)
  obtain ⟨_,_,h⟩ := Betti.adicComparison w
  let t := LinearEquiv.ofBijective _ (h (HTheory.sp_var Y) m)
  exact (representation X m ι).dim.trans
    (Module.finrank_baseChange.trans (e.finrank_eq.trans
      (Module.finrank_baseChange.symm.trans t.finrank_eq)))

open GlobalLanglandsGroup Hasse.System OAI.AlgebraicGeometry.Langlands.EtaleTheory.System

public theorem trivialMultiplicity {L : System F E} {σ : E →+* ℂ}
    {m : ℕ} {ι : QpBar p ≃+* ℂ} {A : Isobar F} (h : L.Matches σ m ι A) :
    A.mult (TotalCusp.of (UCusp.trivial F)) = (L.rep σ m ι).tateRank m := by
  obtain ⟨_, _, T, _⟩ := tower
  let := Final.parameterRH T
  let e := ClosureHom.of (algebraMap ℚ F)
  obtain ⟨P, b⟩ := Witness.exists_witness (L := L) (σ := σ) (m := m) (ι := ι) T.K e
  have one : Isobar.globalParam T.K e {TotalCusp.of (UCusp.trivial F)} = 1 := by
    unfold Isobar.globalParam
    rw [Isobar.coeff_singleton]
    change (GlobalLanglandsGroup.coeff T.K e (UCusp.trivial F)).toParam = 1
    rw [coeff_trivial, URep.Class.toParam_one]
  rw [← Isobar.pairing_singleton, Isobar.pairing_globalParam T.K e, one, b.matches_iff.mp h]
  exact b.image.rank

public theorem extensions (L : CoeffSystem F E) :
    ∀ᶠ v in cofinite, Nonempty (L.Extension v) := by
  filter_upwards [eventually_all.mpr (fun i => one_aligned (L.obj i))] with v hv
  choose Q e using hv
  exact ⟨⟨⟨_, Q⟩, (aligned_family _ _ e).some⟩⟩

open CoeffSystem

public theorem data_of_identification {E' : Type} [Field E'] {L : CoeffSystem F E}
    {M : CoeffSystem F E'} {σ : E →+* ℂ} {σ' : E' →+* ℂ}
    (h : (L.map σ).Identification (M.map σ')) (m : ℕ) (ι : QpBar p ≃+* ℂ) :
    L.system.data σ m ι = M.system.data σ' m ι := by
  obtain ⟨_, _, T, _⟩ := tower
  let := Final.parameterRH T
  let e := ClosureHom.of (algebraMap ℚ F)
  have i := iso_of_identification σ m ι testDescentActual σ' h
  obtain ⟨P, a⟩ := Witness.exists_witness (L := L.system) (σ := σ) (m := m) (ι := ι) T.K e
  have b : Witness M.system σ' m ι P := .of_satake a.unitary (a.satake.of_char i.symm.char)
  simpa [System.data, EulerData.translate_translate] using congrArg
    (fun D => D.translate (-(((m : ℤ) : ℂ) / 2)))
    (a.image.translate.trans b.image.translate.symm)

public theorem trivialPresentation {L : CoeffSystem F E} {σ : E →+* ℂ} {X : Var F}
    (h : L.TrivialCoeff σ X) (m d : ℕ)
    (ι : QpBar p ≃+* ℂ) :
    (∀ η : F →+* ℂ,
      (L.system.rep σ m ι).dim = Module.finrank ℂ (B.H X η m)) ∧
    L.system.finitePart σ d ι = (Constant.coeff X).system.finitePart inc d ι := by
  obtain ⟨r⟩ := h
  constructor
  · exact fun η => (iso_of_identification σ m ι testDescentActual inc r).dim.trans
      (bettiNumber X m ι η)
  · unfold finitePart
    simp only [data_of_identification r]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
