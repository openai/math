module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Intertwiner
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Splitting surjections of bundles; H¹ vanishing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

variable {k : Type} [CommRing k] {D : Display k}
variable {G H J : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group J] [TopologicalSpace J]
variable {S T U : Type} {σ : Sheeting G S} {τ : Sheeting G T}
variable {ι j : Type} [Fintype ι] [Fintype j] [DecidableEq ι] [DecidableEq j]


variable [IsTopologicalGroup G] [CompactSpace G]

open MeasureTheory
open scoped Matrix.Norms.Elementwise


private theorem avg_lift
    {M N : Type} [NormedAddCommGroup M] [NormedAddCommGroup N] [NormedSpace ℝ M]
    [NormedSpace ℝ N] [CompleteSpace M] [CompleteSpace N]
    (a : G → M →L[ℝ] M) (n : N) (m : M)
    (p : M →L[ℝ] N) (hm : ∀ g, p (a g m) = n)
    (mul : ∀ g h, a (g*h) m = a g (a h m))
    (hc : Continuous fun g => a g m) :
    ∃ x, (∀ g, a g x = x) ∧ p x = n := by
  borelize G
  let K : TopologicalSpace.PositiveCompacts G := ⟨⟨Set.univ,isCompact_univ⟩,by
    change (interior Set.univ).Nonempty
    simp⟩
  let μ := Measure.haarMeasure K
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have hi : Integrable (fun g => a g m) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨∫ g, a g m ∂μ, fun g => ?_, ?_⟩
  · rw [← (a g).integral_comp_comm hi]
    simpa only [← mul] using integral_mul_left_eq_self (μ := μ) (fun h => a h m) g
  · rw [← p.integral_comp_comm hi]
    simp [hm]




private theorem avg_raw
    {M N : Type} [NormedAddCommGroup M] [NormedAddCommGroup N] [NormedSpace ℝ M]
    [NormedSpace ℝ N] [CompleteSpace M] [CompleteSpace N]
    (a : ActOn G M) (lin : ∀ g (x y : M), a.ap g (x+y) = a.ap g x + a.ap g y)
    (scale : ∀ g (r : ℝ) x, a.ap g (r • x) = r • a.ap g x)
    (π : M → N) (cont : Continuous π) (add : ∀ x y, π (x+y) = π x + π y)
    (smul : ∀ (r : ℝ) x, π (r • x) = r • π x)
    {n : N} {m : M} (h : ∀ g, π (a.ap g m) = n) :
    ∃ x, (∀ g, a.ap g x = x) ∧ π x = n :=
  avg_lift (fun g => ⟨⟨⟨a.ap g, lin g⟩, scale g⟩,
      a.continuous.comp (continuous_const.prodMk continuous_id)⟩)
    n m ⟨⟨⟨π,add⟩,smul⟩,cont⟩ h (fun _ _ => a.ap_mul ..)
    (a.continuous.comp (continuous_id.prodMk continuous_const))

omit [IsTopologicalGroup G] [CompactSpace G] in
private theorem matrixLinear (V : SheetRep σ ι) (W : SheetRep σ j) (g : G)
    (x y : S → Matrix ι j ℂ) (r : ℝ) :
    (W.matrixAct V).ap g (x + y) = (W.matrixAct V).ap g x + (W.matrixAct V).ap g y ∧
      (W.matrixAct V).ap g (r • x) = r • (W.matrixAct V).ap g x := by
  simp [funext_iff, SheetRep.matrixAct,carryMat,Matrix.add_mul,Matrix.mul_add]

variable [Finite S]

open SheetRep
theorem SheetRep.Intertwines.compact_split
    {V : SheetRep σ ι} {W : SheetRep σ j} {p} (hp : V.Intertwines W p)
    (surj : ∀ s, ∃ m : Matrix ι j ℂ, p s * m = (1 : Matrix j j ℂ)) :
    ∃ q, W.Intertwines V q ∧ ∀ s, p s * q s = 1 := by
  cases nonempty_fintype S
  choose m hm using surj
  let π (x : S → Matrix ι j ℂ) (s : S) := p s * x s
  have ha (g) : π ((W.matrixAct V).ap g m) = 1 := by
    funext t
    obtain ⟨s,rfl⟩ := EquivLike.surjective (σ g) t
    change p (σ g s) * ((W.matrixAct V).ap g m (σ g s)) = 1
    simp only [matrixAct, Shuffle.inv_apply_apply,carryMat]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp, Matrix.mul_assoc _ _ (m s),
      hm, Matrix.mul_one,Units.mul_inv]
  obtain ⟨q,hq,h⟩ := avg_raw (W.matrixAct V)
    (fun g x y => (matrixLinear V W g x y 0).1)
    (fun g r x => (matrixLinear V W g x x r).2) π
    (continuous_pi fun s => continuous_const.matrix_mul (continuous_apply s))
    (fun x y => funext fun s => Matrix.mul_add (p s) (x s) (y s))
    (fun r x => funext fun s => Matrix.mul_smul (p s) r (x s)) ha
  exact ⟨q,fun g => (W.matrixAct_eq V g q q).mp (hq g),congrFun h⟩



/-- On associated frames (all bundles by essential surjectivity), every
surjection splits. Thus H¹ vanishing: we use the standard definition via
extensions of the unit object, necessarily locally split and thus
extensions of bundles as formulated here. -/
theorem Universal.bundle_ext_split {L : TransLaw D G} (u : Universal L)
    (V : SheetRep σ ι) (W : SheetRep σ j)
    (b : (V.bundle L).Hom (W.bundle L))
    (surj : ∀ X x s, ∃ m : Matrix ι j ℂ, b.val X x s * m = 1) :
    ∃ a, b.comp a = .id (W.bundle L) := by
  obtain ⟨p,⟨hp,rfl⟩,-⟩ := u.bundle_read b
  obtain ⟨X,⟨x⟩⟩ := u.hasTest
  obtain ⟨q,hq,h⟩ := hp.compact_split (surj X x)
  refine ⟨hq.hom L, SheetBundle.Hom.ext ?_⟩
  funext Y
  exact ContinuousMap.ext fun _ => funext h

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
