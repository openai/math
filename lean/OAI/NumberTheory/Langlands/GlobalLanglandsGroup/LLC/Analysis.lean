module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC.Ratio
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ramanujan
public import OAI.NumberTheory.Langlands.RS.PairAPI
public import OAI.NumberTheory.Langlands.StrongAPI
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
public import OAI.NumberTheory.Langlands.ParamFamily.InductionAPI
public import OAI.NumberTheory.Langlands.IndFiniteAPI
import OAI.NumberTheory.Langlands.IsInduction
import OAI.NumberTheory.Langlands.UnitaryInd
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.Param.ArchInd
import OAI.NumberTheory.Langlands.ArchFactors
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.EulerData.IsInduction.Induction
import OAI.NumberTheory.Langlands.Place.WithInfinite
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Analytic ratios

For unitary global parameters: the L/dual-L ratio, omitting archimedean epsilon factors.
Compare to pairs via global Rankin–Selberg, and to the ratio for induced parameters via
the local induction rules.

The matching of conductors on USC in `WeakRec` is not needed here (it enters later for the
local unramified twist comparison). No matching of local epsilon is assumed.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC

open _root_.NumberField _root_.Filter ParamFamily

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {ι : ClosureHom ℚ F} {κ : ClosureHom ℚ E}
  (P : Param (ZF K ι))

private def D : EulerData F := P.locFamily.euler

private def L : MerUnits := (D P).archFactor * (D P).L

private def A : MerUnits := .const (∏ v, (P.locInf v).archEps)

private def R : MerUnits := L P / (L P.dual).reflect 1 / A P

private lemma A_add (Q : Param (ZF K ι)) : A (P + Q) = A P * A Q := by
  simp [A, Param.locInf, Finset.prod_mul_distrib]

private lemma A_ind [LocMackey K] (a : MotionArc K ι κ) {X Y : Param (ZF K κ)}
    (hd : X.dim = Y.dim) :
    A (X.ind a.map) / A (Y.ind a.map) = A X / A Y := by
  classical
  let b : LocalMaps a.f.base := default
  unfold A
  rw [← map_div, ← map_div, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib,
    ← Fintype.prod_fiberwise (fun w => InfinitePlace.comap w a.f.base)]
  apply congrArg
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Param.locFamily_infinite, ← Param.locFamily_infinite,
    Param.locFamily_ind a b, Param.locFamily_ind a b]
  dsimp only [ParamFamily.ind, Param.locFamily_infinite, LocalMaps.mapInf]
  rw [Param.archEps_sum, Param.archEps_sum, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  -- Local induction factor cancels since the dimensions are equal.
  rw [Param.archEps_ind_map (X.locInf _), Param.archEps_ind_map (Y.locInf _)]
  simp [Param.locInf, hd]

private lemma compat : P.locFamily.CompatibleDim :=
  ⟨fun _ => Param.dim_comp .., fun _ => Param.dim_comp ..⟩

private lemma unram [LocSM1 K] : P.locFamily.AlmostUnramified :=
  LocSM1.unram P

private lemma D_zero [EulerTheory] : D (0 : Param (ZF K ι)) = 1 := by
  have e : (0 : Param (ZF K ι)).locFamily = 0 := by
    ext <;> simp [Param.locFin, Param.locInf]
  rw [D, e, eulerLaws.euler_zero]

private lemma D_add [EulerTheory] [LocSM1 K] (Q : Param (ZF K ι)) :
    D (P + Q) = D P * D Q := by
  have e : (P + Q).locFamily = P.locFamily + Q.locFamily := by
    ext <;> simp [Param.locFin, Param.locInf]
  unfold D
  rw [e, eulerLaws.euler_add (unram P) (unram Q)]

private lemma D_ind [InductionTheory] [LocalWeil.IndFiniteAPI] [LocMackey K] [LocSM1 K]
    (a : MotionArc K ι κ) (X : Param (ZF K κ)) :
    (D (X.ind a.map)).IsInduction a.f.base (D X) := by
  have h := Param.isInduction_locFamily a X default
    (fun _ _ => LocalWeil.indFinite_map _ _)
  exact isInduction_euler h (compat _) (compat _) (unram _) (unram _)
    FinPlace.resCard_comp FinPlace.resCard_comp

variable [HasCoeff K] [WeakRec K] [formal : ScRec.AllFormal]
  [strong : ∀ F : Type, ∀ [Field F] [NumberField F], RS.StrongFE F]
  (hr : ∀ F : Type, ∀ [Field F] [NumberField F], Ramanujan F ⊤)

section Pairs

variable (K ι) {n m : ℕ} [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m)

omit formal strong in
private lemma arch_pair (v : InfinitePlace F) :
    (C K ι π * C K ι τ).locInf v = (π.loc v).archParam * (τ.loc v).archParam := by
  rw [← WeakRec.arch (K := K) ι π, ← WeakRec.arch (K := K) ι τ]
  rfl

include hr in
omit formal in
private lemma law : RS.CompletionLaw π τ :=
  RS.StrongFE.law π τ (hr F _ le_top π) (hr F _ le_top τ)

include hr in
/-- On pairs, L agrees by matching Euler factors. -/
private lemma L_pair :
    (D (C K ι π * C K ι τ)).HasContinuation ∧
    L (C K ι π * C K ι τ) = (π.pair τ).archFactor * (π.pair τ).L := by
  have f : (π.pair τ).roots = (D (C K ι π * C K ι τ)).roots := by
    funext v
    rw [UCusp.pair, AutoFamily.pair_roots, ← (ScRec.Formal.isRec (r K ι v)).roots]
    rw [← loc, ← loc]
    rfl
  have g : (π.pair τ).arch = (D (C K ι π * C K ι τ)).arch := by
    funext v
    rw [UCusp.pair, AutoFamily.pair_arch, ← arch_pair K ι]
    rfl
  have h := (law hr π τ).continuation
  refine ⟨h.congr_roots f, ?_⟩
  rw [L, EulerData.archFactor, EulerData.archFactor, EulerData.shifts, EulerData.shifts, g,
    h.L_eq_of_roots f]

omit formal strong in
private lemma eps_split (f : Place F → MerUnits) (hf : ∀ᶠ v in cofinite, f v = 1) :
    FiniteProduct (fun v => f (.finite v))
      ((∏ᶠ v, f v) / ∏ v, f (.infinite v)) := by
  have h : (Function.mulSupport f).Finite := hf
  filter_upwards [Place.tendsto_withInfinite.eventually (eventually_ge_atTop h.toFinset)] with s hs
  have e : Function.mulSupport f ⊆ Place.withInfinite s :=
    fun v hv => hs (h.mem_toFinset.mpr hv)
  rw [finprod_eq_prod_of_mulSupport_subset f e, Place.prod_withInfinite, mul_div_cancel_right]

variable [LocSM1 K] [Satake.Classify]

include K ι in
omit strong in
private lemma spherical : π.loc.SphericalAE := by
  filter_upwards [LocSM1.unram (C K ι π)] with v hv
  rw [loc, (ScRec.Formal.isRec _).unramified] at hv
  exact (HilbDual.spherical_toIrr _).mp hv

include hr in
/-- On pairs, R is the product of local RS epsilon factors (at finite places). -/
private lemma R_pair [Stabilizers K] [WeakCorr K] [RS.PairTheory F] :
    FiniteProduct (fun v =>
      FiniteRS.pairEpsilon (stdCharacter _) (here π v) (here τ v))
      (R (C K ι π * C K ι τ)) := by
  have dual : (C K ι π * C K ι τ).dual = C K ι π.dual * C K ι τ.dual := by
    simp [C, WeakCorr.dual]
  have eps := eps_split _ (RS.PairTheory.law π.loc τ.loc (hr F _ le_top π) (hr F _ le_top τ)
    (spherical K ι π) (spherical K ι τ)).cofinite
  simp only [RS.pairEpsilon_nonarch, RS.pairEpsilon_arch] at eps
  rw [R, dual, (L_pair K ι hr _ _).2, (L_pair K ι hr _ _).2, (law hr π τ).ratio,
    mul_div_cancel_right, A, map_prod]
  simp_rw [arch_pair]
  exact eps

end Pairs

variable [Corr K] [EulerTheory] [LocSM1 K] {P}
include hr

/-- Extend continuation to all unitary global parameters by surjectivity. -/
private lemma continuation (hp : P.Unitary) : (D P).HasContinuation := by
  induction P using Param.simple_induction with
  | zero => rw [D_zero]; exact EulerData.hasContinuation_one
  | add P Q i j =>
    obtain ⟨h, k⟩ := Param.unitary_add.mp hp
    rw [D_add]
    exact (i h).mul (j k)
  | simple P hs =>
    obtain ⟨n, _, π, rfl⟩ := surj P hp hs
    obtain ⟨m, _, τ, e⟩ := surj (1 : Param (ZF K ι)) Param.unitary_one Param.simple_one
    simpa [e] using (L_pair K ι hr π τ).1

private lemma L_add {Q : Param (ZF K ι)} (hp : P.Unitary) (hq : Q.Unitary) :
    L (P + Q) = L P * L Q := by
  unfold L
  rw [D_add, EulerData.archFactor_mul, (continuation hr hp).L_mul (continuation hr hq)]
  exact mul_mul_mul_comm ..

variable [LocMackey K] [InductionTheory] [LocalWeil.IndFiniteAPI]

private lemma L_ind (a : MotionArc K ι κ) {X : Param (ZF K κ)} (hx : X.Unitary) :
    L (X.ind a.map) = L X := by
  have i := D_ind a X
  obtain ⟨_, h⟩ := (continuation hr (hx.ind a.map)).exists_growth
  unfold L
  rw [i.archFactor, i.L_eq h (continuation hr hx)]

variable (K)

public theorem ratio [Stabilizers K] [WeakCorr K] [Satake.Classify]
    [∀ (F : Type) [Field F] [NumberField F], RS.PairTheory F] :
    Nonempty (Ratio K) := by
  refine ⟨⟨R, ?_, fun i _ _ _ _ π τ => R_pair K i hr π τ, ?_⟩⟩
  · intro F _ _ ι P Q hp hq
    unfold R
    rw [L_add hr hp hq, Param.dual_add, L_add hr hp.dual hq.dual, map_mul, A_add,
      mul_div_mul_comm, mul_div_mul_comm]
  · intro F E _ _ _ _ ι κ a X Y hx hy hd
    unfold R
    rw [L_ind hr a hx, L_ind hr a hy,
      Param.dual_ind, Param.dual_ind, L_ind hr a hx.dual, L_ind hr a hy.dual,
      div_div_div_comm, A_ind a hd, div_div_div_comm]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC
