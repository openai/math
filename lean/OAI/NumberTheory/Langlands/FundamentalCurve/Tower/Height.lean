module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HeightConclusion.TowerConclusion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Harmonic
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.CommonCurve
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryFC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Retained
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductForms

@[expose] public section
noncomputable section

/-!
# The height space
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ED Level ArithmeticIntersections _root_.MeasureTheory
open scoped Real ENNReal

variable [Division] {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B) [T.Valid]

/-- Construction of the Hilbert space as stated in `fc:main:harmonic`;
description as a unitary representation. The full space `T.height`
with its action, Lie levels etc.: see `T.HeightConclusion`.

`TimeDecomp` says Hilbert sum (including that it exhausts);
`TimeMode` convention for the summands agrees exactly for the right
action (defined by inversion). `UDual` as throughout the series. -/
structure HeightAndAction : Prop extends T.HeightConclusion where
  fixed (q : LieQuotient T.K) (v : T.height) :
    v.val ∈ (lie q).height ↔ ∀ k ∈ (lie q).kernel, T.heightRep.ρ (1, k) v = v
  energy (q : LieQuotient T.K) :
    IsSpectrum (T.motion q).retainedᶜ (T.motion q).law
  multiplicity (q : LieQuotient T.K) :
    ∃ d : (lie q).heightRep.TimeDecomp, ∀ (ρ : UDual q.G) t,
      (d.mult (ρ,t) : ℝ≥0∞) =
        ENNReal.ofReal (ρ.dim / (2 * π)) *
          modeMeasure (T.motion q).retainedᶜ (T.motion q).law ρ {t}

variable [HaveHeightSpectrum]

theorem heightAndAction_of [HaveLevelWave] (h : T.HeightConclusion) :
    T.HeightAndAction where
  toHeightConclusion := h
  fixed q := T.heightSpectrum.fixed (lie q)
  energy q := (motion_wave q).spectrum
  multiplicity q := by
    obtain ⟨d,hd⟩ := (T.heightSpectrum.realizes (lie q)).exists_decomp
    refine ⟨d,fun ρ t => (hd _).symm.trans ?_⟩
    change Wave.freq ρ {t} = _
    rw [freq_lie]
    rfl

open Forms Sites _root_.CategoryTheory _root_.Filter _root_.Topology

variable [SecondCountableTopology T.K]
local notation "L" => full (T := T)
variable [Points B.k] (o : (Level.full (T := T)).ground.Retained)

/-- Approvals/decorations for the harmonic sheaf on the common cover. -/
abbrev harmonicFamilies : Deco.Family T.commonSite :=
  ((L).game.cSetup true (L).score o).family

/-- Ω. -/
abbrev harmonicSections := (T.harmonicFamilies o).O

/-- Height theorem, relative to an identification of global harmonic sections. -/
structure HasHeightSpace (e : T.harmonic ≃ₗ[ℂ] Γₘ (T.harmonicSections o)) :
    Prop extends T.HeightAndAction where
  omega : Presheaf.IsSheaf T.commonSite.J (T.harmonicSections o)
  moves (z) : (T.harmonicFamilies o).Mapping (T.harmonicFamilies o) (T.coverTurn z)
  sequences (x y) : (T.harmonicFamilies o).Converges (fun i => e (x i)) (e y) ↔
    Tendsto x atTop (𝓝 y)
  action (z v) : (moves z).gpull (e v) = e (T.harmonic.pull z v)

/-- `fc:main:harmonic`. -/
def HeightSpace : Prop :=
  Nonempty (L).ground.Retained ∧ ∀ o, ∃ e, T.HasHeightSpace o e

theorem hasHeightSpace_of [(L).CompactLaws] [HaveOmega B.k] [IsSite T.commonSite]
    (a : T.HeightAndAction)
    {l : ((L).game.cSetup true (L).score o).Leaf T.harmonic}
    (s : Product.Solo (L).ground (L).cDeck l (L).divDeg) :
    T.HasHeightSpace o s.forms where
  toHeightAndAction := a
  omega := s.forms_isSheaf
  moves z := (s.compare z).mapping
  sequences := s.converges
  action z v := (s.moves z).forms v

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
