module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Twist
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RealCusp
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Transfer
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.Param.TimeBlocks
import OAI.NumberTheory.Langlands.Param.TimeTrivialBasic
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge

/-!
# Transfer between two curves

Extend the unitary bijection to all simple parameters (adding real twists on the
automorphic side); use the description of parameters as multisets of simples. To see
that time-triviality is preserved, it suffices to compare the determinants of
corresponding simples at pure times. This is available from the Picard compatibility.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasCoeff K] [Corr K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) {n : ℕ} [NeZero n]

private def label (π : UCusp F n) : UDual (ZF K ι) :=
  ⟨coeff K ι π, Corr.simple K ι π⟩

private theorem coeff_eq (σ : RealCusp F n) :
    σ.coeff K ι = Param.timeBlock (label K ι σ.π) σ.exponent := rfl

public theorem realCuspCorr : RealCuspCorr K where
  simple ι _ _ σ := by rw [coeff_eq]; apply Param.simple_timeBlock
  dim ι _ _ σ := by rw [coeff_eq, Param.dim_timeBlock]; exact Corr.dim K ι σ.π
  unitary ι _ _ σ x := by rw [coeff_eq, Param.twist_timeBlock, Param.unitary_timeBlock]
  injective ι _ _ := by
    rintro ⟨π, x⟩ ⟨π', x'⟩ e
    rw [coeff_eq, coeff_eq, Param.timeBlock_inj] at e
    exact congrArg₂ RealCusp.mk (Corr.injective K ι (congrArg Subtype.val e.1)) e.2
  surjective ι _ _ P hs hd := by
    obtain ⟨⟨x, t⟩, -, rfl⟩ := Param.timeLabelling.surj hs
    change (Param.timeBlock x t).dim = _ at hd
    rw [Param.dim_timeBlock] at hd
    obtain ⟨π, h⟩ := Corr.surjective K ι x.1 x.2 hd
    exact ⟨⟨π, t⟩, by rw [coeff_eq]; exact Param.timeBlock_inj.mpr ⟨Subtype.ext h, rfl⟩⟩

private theorem simple_add_iff {G : Type} [Group G] [TopologicalSpace G]
    (A B : Param G) :
    (A + B).Simple ↔ A.dim = 0 ∧ B.Simple ∨ A.Simple ∧ B.dim = 0 := by
  rw [Param.dim_eq_zero_iff, Param.dim_eq_zero_iff]
  constructor
  · intro h
    rcases h.eq_zero_or_eq_zero with rfl|rfl
    · exact Or.inl ⟨rfl, zero_add B ▸ h⟩
    · exact Or.inr ⟨add_zero A ▸ h, rfl⟩
  · rintro (⟨rfl, h⟩ | ⟨h, rfl⟩)
    · simpa only [zero_add]
    · simpa only [add_zero]

variable [HasPicard K] [Picard K] [TwistCorr K]

private theorem det (σ : RealCusp F n) (t : Multiplicative ℝ) :
    (σ.coeff K ι).det (t, 1) =
    Complex.exp ((σ.exponent : ℂ) * t.toAdd) ^ n *
      σ.π.central ((IdeleClass.sectionTime F t)⁻¹) := by
  rw [RealCusp.coeff, Param.det_twist, URep.Class.dim_toParam, URep.Class.det_toParam,
    Corr.dim, TwistCorr.det, picardGeom_apply, Picard.split]
  rfl

variable [HasLoc K]
  (K' : Type) [Group K'] [TopologicalSpace K'] [GalCompact K'] [HasCoeff K'] [Corr K']
  [HasPicard K'] [Picard K'] [TwistCorr K'] [HasLoc K']

public theorem transfer
    (loc : ∀ {F : Type} [Field F] [NumberField F] (ι ι' : ClosureHom ℚ F)
      {n : ℕ} [NeZero n] (σ : RealCusp F n),
      (σ.coeff K' ι').locFin = (σ.coeff K ι).locFin ∧
      (σ.coeff K' ι').locInf = (σ.coeff K ι).locInf) :
    Transfer K K' := by
  have := realCuspCorr K
  have := realCuspCorr K'
  constructor
  intro F _ _ ι ι' P
  induction P using Param.simple_induction with
  | zero =>
    exact ⟨0, rfl, rfl, by simp⟩
  | simple P hs =>
    generalize hn : P.dim = n
    have : NeZero n := ⟨hn ▸ hs.dim_pos.ne'⟩
    obtain ⟨σ, rfl⟩ := RealCuspCorr.surjective ι P hs hn
    have hs' : (σ.coeff K' ι').Simple := RealCuspCorr.simple _ _
    refine ⟨σ.coeff K' ι', (loc ι ι' σ).1, (loc ι ι' σ).2, ?_, iff_of_true hs' hs, ?_, ?_⟩
    · rw [RealCuspCorr.dim]
    · rw [coeff_eq, coeff_eq, Param.unitary_timeBlock, Param.unitary_timeBlock]
    · rw [hs'.timeTrivial_iff, hs.timeTrivial_iff]
      simp only [det]
  | add A B ha hb =>
    obtain ⟨A', fa, ia, da, sa, ua, ta⟩ := ha
    obtain ⟨B', fb, ib, db, sb, ub, tb⟩ := hb
    refine ⟨A' + B', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext v
      exact congrArg₂ (· + ·) (congrFun fa v) (congrFun fb v)
    · funext v
      exact congrArg₂ (· + ·) (congrFun ia v) (congrFun ib v)
    · rw [Param.dim_add, Param.dim_add, da, db]
    · rw [simple_add_iff, simple_add_iff, da, db, sa, sb]
    · rw [Param.unitary_add, Param.unitary_add, ua, ub]
    · rw [Param.timeTrivial_add, Param.timeTrivial_add, ta, tb]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
