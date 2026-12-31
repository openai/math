module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.AllVectors
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.MarkerAPI
public import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Realized marker candidates: geometric properties
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

open ProbabilityTheory

namespace Unit

open Langlands

variable {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]

def ofUnit (x : Score2 A) : Score2 A := dilate √(rk (⊤ : A)) x
def toUnit (x : Score2 A) : Score2 A := dilate (√(rk (⊤ : A)))⁻¹ x

lemma continuousOf : Continuous (ofUnit (A := A)) :=
  continuous_const.dilate continuous_id

lemma scale (x : Score2 A) {t : ℝ} (ht : 0 ≤ t) :
    ofUnit (dilate t x) = dilate t (ofUnit x) := by
  unfold ofUnit
  rw [dilate_dilate _ (by positivity) ht, dilate_dilate _ ht (by positivity), mul_comm]

lemma add (x y : Score2 A) :
    ofUnit (coneAdd x y) = coneAdd (ofUnit x) (ofUnit y) :=
  dilate_coneAdd x y (by positivity)

variable (h : 0 < rk (⊤ : A))
include h

lemma cancel (x : Score2 A) : ofUnit (toUnit x) = x := by
  rw [ofUnit, toUnit, dilate_dilate _ (by positivity) (by positivity),
    mul_inv_cancel₀ (by positivity), one_dilate]

lemma nd (x y : Score2 A) : (ofUnit x).nd2 (ofUnit y) = dist x y := by
  rw [Score.nd2, ← Score2.dist_eq, ofUnit, ofUnit, dist_dilate _ _ (by positivity),
    mul_div_cancel_left₀ _ (by positivity)]

lemma np (x y : Score2 A) : (ofUnit x).npair (ofUnit y) = pairing x y := by
  rw [Score.npair, ← Score2.pairing_eq, ofUnit, ofUnit,
    pairing_dilate _ _ (by positivity), pairing_dilate_right _ _ (by positivity),
    ← mul_assoc, Real.mul_self_sqrt h.le, mul_div_cancel_left₀ _ h.ne']

lemma np' (x y : Score2 A) : pairing (toUnit x) (toUnit y) = x.npair y := by
  rw [← np h, cancel h, cancel h]

end Unit

namespace Realization
open _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Unit Canvas

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : Type} [MetricSpace X] {p : X} {b : Bath ι p}
  {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {g : Graph b M} {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]
  (R : Realization g A)

def D : Canvas ι M (Score2 A) where
  T v x := toUnit (R.line v x)
  minus e := toUnit (R.minus e)

lemma shadow : Shadow g R.D (‖·‖ = 1) := by
  constructor
  · intro v w x y hx hy
    exact (np' R.pos _ _).trans (R.pair_line _ hx _ hy)
  · intro e f he hf
    exact (np' R.pos _ _).trans (R.pair_minus he hf)
  · intro v x hx f hf
    exact (np' R.pos _ _).trans (R.pair_mixed _ hx hf)

lemma ofT (v x) : ofUnit (R.D.T v x) = R.line v x := cancel R.pos _
lemma ofM (e) : ofUnit (R.D.minus e) = R.minus e := cancel R.pos _

def Z (v : M) (x : Vec ι) : Score2 A := ofUnit (R.D.mark v x)

lemma cases_Z (h : Resolved R.D) (v x) :
    R.Z v x = 0 ∨ ∃ (z : M) (e : Vec ι) (a : ℝ),
      ‖z‖ = 1 ∧ ‖e‖ = 1 ∧ 0 ≤ a ∧ R.Z v x = dilate a (R.Z z e) := by
  rcases h.cases_mark v x with hx | ⟨z,e,a,hz,he,ha,heq⟩
  · left; simp [Z,hx,ofUnit]
  · right
    exact ⟨z,e,a,hz,he,ha,by rw [Z, Z, heq, Unit.scale _ ha, mark_unit _ _ he]⟩

lemma output (h : Resolved R.D)
    (hlaw : ∀ v x, (R.Z v x).nlaw =
      gaussianReal 0 ((R.Z v x).npair (R.Z v x)).toNNReal) :
    R.Output R.Z where
  pair v w e f := (np R.pos _ _).trans (h.pair ..)
  law := hlaw
  approx v e he t ht := by
    rw [Z, mark_unit _ _ he, ← h.reg.approx v he ht, ← nd R.pos,
      r, shift, Unit.add, Unit.scale _ ht.le, Unit.scale _ ht.le, ofT, ofM,
      Score2.coneAdd_eq, Score2.dilate_eq, Score2.dilate_eq]
    rfl

lemma unit_geom (h : Resolved R.D) (dim : 4 ≤ Fintype.card ι)
    {v : M} (hv : ‖v‖ = 1) {e : Vec ι} (he : ‖e‖ = 1) :
    (R.Z v e).npair (R.Z v e) = 2 ∧
    R.line v e = coneAdd (R.Z v e) (R.line v (-e)) ∧
    (R.line v e).npair (R.line v (-e)) = 0 ∧
    ∃ y : ℕ → Vec ι, (∀ n, LinearIndependent ℂ ![e, y n] ∧ 1 + ⟪e, y n⟫_ℂ = 0) ∧
      Tendsto (fun n => R.line v (y n)) atTop (𝓝 (R.line v (-e))) := by
  obtain ⟨hp,y,hy,ht⟩ := h.reg.approx_opposite dim hv he
  refine ⟨?_, ?_, (np' R.pos _ _).symm.trans hp, y, hy, ?_⟩
  · rw [Z, np R.pos, h.pair, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv, he]
    simp
  · rw [Z, mark_unit _ _ he, ← R.ofT v (-e), ← Unit.add, h.reg.unit_shift hv he, ofT]
  · simpa only [Function.comp_def, ofT] using ((continuousOf.tendsto _).comp ht)

end Realization
end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
