module

public import OAI.NumberTheory.Langlands.Parameter
public import OAI.NumberTheory.Langlands.GaloisReciprocity.PairTest
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RankOne
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Genuine
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.ParamTools
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
import OAI.NumberTheory.Langlands.Param.FamilyOps
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.Param.TimeTrivialBasic
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.URep.Class.Left
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# The analytics in Hasse–Weil: use the isobar

Apply the paired test against the trivial representation.
A pole comes from a shifted trivial constituent; time-triviality
forces zero shift.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Analysis.Langlands

open EulerData GlobalLanglandsGroup PairTest

variable {F : Type} [Field F] [NumberField F]

private theorem central {D : EulerData F} {ε : ℂˣ} {m : ℝ → ℕ}
    (h : Profile D ε m)
    (h0 : ∀ c, 0 < m c → c = 0)
    (gamma : D.archFactor.ord 0 ≤ -(m 0 : ℤ)) :
    CentralDivisor D (m 0) := by
  have l : D.completedCentered.ord 0 = -(m 0 : ℤ) := by
    simpa using h.order 0 (by simp)
  have r : D.completedCentered.ord 1 = -(m 0 : ℤ) := by
    simpa using h.order 1 (by simp)
  have poles {s} (p : D.completedCentered.ord s < 0) : s = 0 ∨ s = 1 := by
    have x := h.poles s p
    rw [h.order s x] at p
    have hi := neg_eq_zero.mp (h0 (-s.im) (by omega))
    exact x.imp (fun hr => Complex.ext hr hi) (fun hr => Complex.ext hr hi)
  refine ⟨h.tempered, h.cont, l, r, poles, h.rh _, ?_, ?_⟩
  · rwa [ord_completedCentered, h.tempered.ord_completed (by simp)] at r
  · intro s hs
    have p : D.completedCentered.ord s < 0 := by
      rw [ord_completedCentered]
      exact lt_of_le_of_lt (ord_completed_le ..) hs
    rcases poles p with rfl|rfl
    · rw [ord_completedCentered, ord_completed] at l
      omega
    · rfl


variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] {e : ClosureHom ℚ F}

section
variable [HasCoeff K] [HasPicard K] [WeakCorr K] [TwistCorr K]

private theorem standard_mult_zero [Corr K] (A : Isobar F) :
    A.mult (.of ((UCusp.trivial F).shift 0)) =
      (1 : Param _).homDim (A.globalParam K e) := by
  rw [UCusp.shift_zero, ← Isobar.pairing_singleton, Isobar.pairing_globalParam K e]
  have z : (Isobar.of (UCusp.trivial F)).globalParam K e = 1 := by
    simp only [Isobar.globalParam, Isobar.coeff_of, coeff_trivial, URep.Class.toParam_one]
  rw [← z]
  rfl

variable [Picard K]

private theorem shifted_char (c : ℝ) (z : ZF K e) :
    (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.coeff K e ((UCusp.trivial F).shift c)).toParam.char z = timeChar c z.1 := by
  have h : Real.log (IdeleClass.modulus F (picardGeom K e z)) = z.1.toAdd := by
    apply neg_injective
    change (IdeleClass.time F (picardGeom K e z)).toAdd = _
    rw [picardGeom_apply, map_inv, Picard.time]; rfl
  erw [UCusp.shift, TwistCorr.twist, coeff_trivial, one_mul, URep.Class.char_toParam,
    URep.Class.char_lineUnit]
  change (HeckeChar.normPow F (Complex.I*c) (picardGeom K e z) : ℂ) = _
  rw [HeckeChar.coe_normPow, h]
  rfl

private theorem only_zero_shift (A : Isobar F) (h : (A.globalParam K e).TimeTrivial)
    (c : ℝ) (p : 0 < A.mult (.of ((UCusp.trivial F).shift c))) : c = 0 := by
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem ((Isobar.mult_pos ..).mp p)
  rw [Isobar.globalParam, Isobar.coeff_cons, URep.Class.toParam_add, Param.timeTrivial_add] at h
  apply timeChar_injective
  ext t
  have u : (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.coeff K e ((UCusp.trivial F).shift c)).toParam.TimeTrivial := h.1
  simpa [shifted_char] using u t 1

end

variable [FullLocal K] [FullLocalBasic K] [GenuineWeil K]

private theorem arch_order (X : URep.Class (ZF K e)) :
    X.toParam.locFamily.euler.archFactor.ord 0 ≤ -((1 : Param _).homDim X.toParam : ℤ) := by
  change X.euler.archFactor.ord 0 ≤ _
  let χ := (timeChar 0).comp (ContinuousMonoidHom.fst _ (KF K e))
  have u : (Param.line χ).homDim X.toParam = X.timeMult 0 :=
    (Param.rep_line _).homDim X.rep_toParam
  rw [show χ = 1 from by ext; simp [χ], Param.line_one] at u
  rw [u]
  simpa using X.ord_archFactor_le 0

variable [ParamFamily.EulerTheory]

private theorem twist [LocCompatible K] (P : Param (ZF K e)) (s : ℂ) :
    (P.twist s).locFamily.euler = P.locFamily.euler.translate s := by
  have h : (P.twist s).locFamily = P.locFamily.twist s :=
    ParamFamily.ext (P.dim_twist s)
      (funext fun _ => P.locFin_twist _ s) (funext fun _ => P.locInf_twist _ s)
  rw [h]
  exact ParamFamily.eulerLaws.euler_twist _ (fun v => v.resCard_comp) _

variable [HasCoeff K] [Corr K] [ParamCorr K]
  [HasPicard K] [WeakCorr K] [TwistCorr K] [Picard K]

private theorem law (rs : RS.ProductTheorem F) (hz : Ze K e)
    (comp : ∀ A : Isobar F, A.pair (.of (UCusp.trivial F)) = A.params.euler)
    (P : Param (ZF K e)) (u : P.Unitary) (t : P.TimeTrivial) :
    ParameterLaw P := by
  obtain ⟨A, rfl⟩ := Isobar.exists_globalParam u
  have d : (UCusp.trivial F).dual = UCusp.trivial F :=
    UCusp.central_injective (by rw [UCusp.central_dual, UCusp.central_trivial, inv_one])
  have h := paired rs hz A (UCusp.trivial F)
  rw [d, comp, ParamCorr.params K e] at h
  constructor
  · rw [← standard_mult_zero]
    apply central h (only_zero_shift A t)
    rw [standard_mult_zero (K := K) (e := e)]
    exact arch_order _
  · refine ⟨_, h.fe.norm_eq_one, ?_⟩
    rw [Param.locFamily_dual, ParamFamily.eulerLaws.euler_dual, h.cont.completedCentered_bar]
    · apply MerUnits.ext; intro z
      simpa using h.fe.eqn_centered z
    · exact ⟨fun _ => u.comp _, fun _ => u.comp _⟩

theorem parameterRH [LocCompatible K]
    (rs : ∀ (F : Type) [Field F] [NumberField F], RS.ProductTheorem F)
    (hz : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F), Ze K e)
    (comp : ∀ {F : Type} [Field F] [NumberField F] (A : Isobar F),
      A.pair (.of (UCusp.trivial F)) = A.params.euler) :
    ParameterRH K where
  twist := twist
  law := law (rs _) (hz _) comp

end OAI.NumberTheory.Langlands.GaloisReciprocity
