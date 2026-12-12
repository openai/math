module

import Mathlib.LinearAlgebra.Dual.Lemmas

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Frame
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ

/-!
# Pairs of framed filtrations

A `Profile` consists of an active frame, a dormant frame and a weight on each coordinate.
Degree `d` represents filtration index `-d`, and weight `w` represents Tate weight `-2w`.
Integral maps preserve weights and respect both filtrations up to specified decay bounds. See
§§L2–4 of the Schanuel manuscript.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Specialization

variable {ι : Type*} {u : Ultrafilter ι}

/-- Two framed filtrations with weights. -/
structure Profile (u : Ultrafilter ι) (I : Type*) [Fintype I] [DecidableEq I] where
  wt : I → ℕ
  act : Frame I (UltraGerm u ℂ)
  dorm : Frame I (UltraGerm u ℂ)

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (K S : LogScale u) -- scale, specialization scale

namespace Profile

/-- Tameness hypotheses on profiles. For a gated dormant frame we ask
it to respect weights, so it remains mild also in shifted coordinates.
Usually its degrees are the weights, but the variable-degree version
is convenient for final estimates. -/
structure Tame (N : ℕ) (X : Profile u I) : Prop where
  wt_le : ∀ i, X.wt i ≤ N
  act_le : ∀ i, X.act.degree i ≤ N
  dorm_le : ∀ i, X.dorm.degree i ≤ N
  act_mat : S.All .mild X.act.mat
  act_coor : S.All .mild X.act.coor
  dorm_mat : K.log.All .sub X.dorm.mat
  dorm_coor : K.log.All .sub X.dorm.coor
  dorm_gate : PreservesWeights X.wt X.wt X.dorm.mat

/-- Morphism condition on moving integral matrices.

The arrow is required to preserve weights (unsigned weight nondecreasing),
and to preserve each filtration (unsigned degree nonincreasing in frame
coordinates). But we allow tiny errors on filtration steps here to package
stability in the arrow rule. -/
structure Arrow (X : Profile u I) (Y : Profile u J) (M : Matrix J I (UltraGerm u ℤ)) : Prop where
  bound : K.log.All .sub M
  wt : PreservesWeights X.wt Y.wt M
  act : ∀ i j, X.act.degree j < Y.act.degree i →
    K.Tiny (X.act.Twist Y.act (M.map (glow u)) i j)
  dorm : ∀ i j, X.dorm.degree j < Y.dorm.degree i →
    S.Low (X.dorm.Twist Y.dorm (M.map (glow u)) i j)

/-- Morphism acting as a quotient. We ask for two different sections. -/
structure Surj (X : Profile u I) (Y : Profile u J) (M : Matrix J I (UltraGerm u ℤ)) : Prop
    extends Arrow K S X Y M where
  act_split : ∃ P : Matrix I J (UltraGerm u ℂ),
    M.map (glow u) * P = 1 ∧ S.All .mild P ∧ Y.act.Arrow X.act P
  dorm_split : ∃ P : Matrix I J (UltraGerm u ℂ),
    M.map (glow u) * P = 1 ∧ K.log.All .sub P ∧
      PreservesWeights Y.wt X.wt P ∧ Y.dorm.Arrow X.dorm P

/-- Morphism acting as a subspace. We ask for two different retractions. -/
structure Inj (X : Profile u I) (Y : Profile u J) (M : Matrix J I (UltraGerm u ℤ)) : Prop
    extends Arrow K S X Y M where
  act_split : ∃ P : Matrix I J (UltraGerm u ℂ),
    P * M.map (glow u) = 1 ∧ S.All .mild P ∧ Y.act.Arrow X.act P
  dorm_split : ∃ P : Matrix I J (UltraGerm u ℂ),
    P * M.map (glow u) = 1 ∧ K.log.All .sub P ∧
      PreservesWeights Y.wt X.wt P ∧ Y.dorm.Arrow X.dorm P

/-- Predicted degree statistic in the size formula, given an active length
function. The shift term enters positively because w ≥ 0 means a nonpositive
mixed Tate weight −2w. -/
def degreeSum (a : ℕ → ℝ) (X : Profile u I) : ℝ :=
  ∑ i, ((X.wt i : ℝ) - a (X.act.degree i) - ((X.dorm.degree i : ℝ) - a (X.dorm.degree i)))

variable {K S}
variable {X : Profile u I} {Y : Profile u J} {M : Matrix J I (UltraGerm u ℤ)}

lemma Arrow.strict (h : K.log.All .sub M) (hw : PreservesWeights X.wt Y.wt M)
    (ha : X.act.Arrow Y.act (M.map (glow u))) (hd : X.dorm.Arrow Y.dorm (M.map (glow u))) :
    Arrow K S X Y M where
  bound := h
  wt := hw
  act i j hij := by
    rw [ha (by beta_reduce; omega)]
    exact K.good_zero
  dorm i j hij := by
    rw [hd (by beta_reduce; omega)]
    exact S.good_zero

lemma Arrow.one : Arrow K S X X 1 :=
  Arrow.strict LogScale.All.sub_one ShiftGE.one
    (by
      unfold Frame.Arrow
      rw [Matrix.map_one _ (map_zero _) (map_one _), Frame.twist_one]
      exact ShiftGE.one)
    (by
      unfold Frame.Arrow
      rw [Matrix.map_one _ (map_zero _) (map_one _), Frame.twist_one]
      exact ShiftGE.one)

end Profile

/-- The specialization scale is properly between `log K` and `K`. -/
structure IntermediateScale : Prop where
  lower : ∀ c : ℝ, ∀ᶠ i in u, c * K.log.height i ≤ S.height i
  upper : ∀ c : ℝ, ∀ᶠ i in u, c * S.height i ≤ K.height i

variable {K S}

namespace Profile

/-- Sufficient condition for stability. -/
lemma Arrow.of_near (hs : IntermediateScale K S) {X Y : Profile u I} {N}
    (hY : Y.Tame K S N)
    (hw : X.wt = Y.wt) (ha : X.act.degree = Y.act.degree) (hd : X.dorm.degree = Y.dorm.degree)
    (ha' : K.All .tiny (X.act.mat - Y.act.mat)) (hd' : S.All .low (X.dorm.mat - Y.dorm.mat)) :
    X.Arrow K S Y 1 where
  bound := LogScale.All.sub_one
  wt := hw ▸ ShiftGE.one
  act i j hij := by
    rw [ha] at hij
    have h : K.All .mild Y.act.coor :=
      fun i j => ((hY.act_coor i j).stepUp hs.upper).toMild
    have h' := h.mul_tiny ha'
    rw [Matrix.mul_sub, Y.act.coor_mul_mat] at h'
    have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
    unfold Frame.Twist
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    simpa only [Matrix.sub_apply, Matrix.one_apply_ne ne, sub_zero] using h' i j
  dorm i j hij := by
    rw [hd] at hij
    have h : S.All .sub Y.dorm.coor :=
      fun i j => (hY.dorm_coor i j).toMild.stepUp hs.lower
    have h' := h.mul_low hd'
    rw [Matrix.mul_sub, Y.dorm.coor_mul_mat] at h'
    have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
    unfold Frame.Twist
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    simpa only [Matrix.sub_apply, Matrix.one_apply_ne ne, sub_zero] using h' i j

end Profile

/-- Sampling frames with fixed degree assignment. -/
def sampleFrame (u : Ultrafilter ι) (d : I → ℕ) (F : ι → Matrix.GeneralLinearGroup I ℂ) :
    Frame I (UltraGerm u ℂ) where
  degree := d
  basis :=
    ⟨matrixGerm u (fun i => (F i).val), matrixGerm u (fun i => ((F i)⁻¹).val),
      by rw [← matrixGerm_mul]; simpa only [← Units.val_mul, mul_inv_cancel, Units.val_one] using
        matrixGerm_one (I := I) (A := ℂ) u,
      by rw [← matrixGerm_mul]; simpa only [← Units.val_mul, inv_mul_cancel, Units.val_one] using
        matrixGerm_one (I := I) (A := ℂ) u⟩

lemma sampleFrame_const (F : Frame I ℂ) (u : Ultrafilter ι) :
    sampleFrame u F.degree (fun _ => F.basis) = F.map (constGerm u) := by
  rfl

lemma twist_sampleFrame (u : Ultrafilter ι)
    (d : I → ℕ) (F : ι → Matrix.GeneralLinearGroup I ℂ)
    (e : J → ℕ) (G : ι → Matrix.GeneralLinearGroup J ℂ)
    (M : ι → Matrix J I ℂ) :
    (sampleFrame u d F).Twist (sampleFrame u e G) (matrixGerm u M) =
      matrixGerm u (fun i => Frame.Twist ⟨d,F i⟩ ⟨e,G i⟩ (M i)) := by
  simp only [Frame.Twist, matrixGerm_mul]
  rfl

lemma arrow_sampleFrame (d : I → ℕ) (F : ι → Matrix.GeneralLinearGroup I ℂ)
    (e : J → ℕ) (G : ι → Matrix.GeneralLinearGroup J ℂ) (M : ι → Matrix J I ℂ)
    (h : ∀ᶠ i in u, Frame.Arrow ⟨d,F i⟩ ⟨e,G i⟩ (M i)) :
    (sampleFrame u d F).Arrow (sampleFrame u e G) (matrixGerm u M) := by
  intro i j hij
  rw [twist_sampleFrame]
  exact Germ.coe_eq.mpr (h.mono fun _ h => h hij)

/-- Sampling the framed flag over an arc. -/
def trail (u : Ultrafilter ι) (A : Arc I) (z : ι → ℂ) : Frame I (UltraGerm u ℂ) :=
  sampleFrame u A.degree (fun i => A.basis (z i))

lemma trail_const (A : Arc I) (z : ℂ) :
    trail u A (fun _ => z) = (A.atPt z).map (constGerm u) := sampleFrame_const (A.atPt z) u

lemma trail_mat (A : Arc I) (z : ι → ℂ) :
    (trail u A z).mat = matrixGerm u (A.mat ∘ z) := rfl

lemma trail_coor (A : Arc I) (z : ι → ℂ) :
    (trail u A z).coor = matrixGerm u (A.coor ∘ z) := rfl

lemma arrow_trail (A : Arc I) (B : Arc J) (z : ι → ℂ) (M : ι → Matrix J I ℂ)
    (h : ∀ᶠ i in u, (A.atPt (z i)).Arrow (B.atPt (z i)) (M i)) :
    (trail u A z).Arrow (trail u B z) (matrixGerm u M) :=
  arrow_sampleFrame _ _ _ _ _ h

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Specialization

/-!
## Weight-respecting subpower splittings

One small descent point for measured flags: if an integral map of subpower
size admits a dormant splitting over complex germs respecting weights,
it also has an *integral* splitting respecting weights after clearing a
subpower denominator. We simply project the entries to the fraction field
of subpower integers by linearity and clear denominators.
-/

section Clear

/-- Simultaneous clearing of denominators for finite subsets. We do not
want any specific representative for the fraction field. -/
private lemma common_denominator {F : Type*} [Field F] (R : Subring F)
    (S : Set F) (hs : S.Finite) (h : S ⊆ Subfield.closure (R : Set F)) :
    ∃ c ∈ R, c ≠ (0 : F) ∧ ∀ x ∈ S, c * x ∈ R := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, R.one_mem, one_ne_zero, by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨c, hc, hc', hc''⟩ := ih ((Set.subset_insert _ _).trans h)
    obtain ⟨d, hd, hd', hdx⟩ : ∃ d ∈ R, d ≠ (0 : F) ∧ d*x ∈ R := by
      have := h (Set.mem_insert x S)
      rw [SetLike.mem_coe, Subfield.mem_closure_iff, Subring.closure_eq] at this
      obtain ⟨a, ha, b, hb, rfl⟩ := this
      by_cases h : b = 0
      · exact ⟨1, R.one_mem, one_ne_zero, by simp [h]⟩
      · exact ⟨b, hb, h, by rwa [mul_div_cancel₀ _ h]⟩
    refine ⟨c*d, R.mul_mem hc hd, mul_ne_zero hc' hd', ?_⟩
    rintro y (rfl | hy)
    · rw [mul_assoc]
      exact R.mul_mem hc hdx
    · rw [mul_comm c d, mul_assoc]
      exact R.mul_mem hd (hc'' _ hy)

/-- Projection scaled to bring finitely many elements back to R. -/
private lemma project {F : Type*} [Field F] (R : Subring F)
    (S : Set F) (hs : S.Finite) :
    ∃ p : F →+ F, p 1 ∈ R ∧ p 1 ≠ 0 ∧
      (∀ x ∈ S, p x ∈ R) ∧ (∀ a ∈ R, ∀ x, p (a*x) = a * p x) := by
  let L := Subfield.closure (R : Set F)
  obtain ⟨q,hq⟩ := Module.Projective.exists_dual_eq_one L (show (1 : F) ≠ 0 from one_ne_zero)
  let f : F →+ F := L.subtype.toAddMonoidHom.comp q.toAddMonoidHom
  obtain ⟨c,hc,hc',hp⟩ := common_denominator R (f '' S) (hs.image _)
    (by rintro x ⟨y, -, rfl⟩; exact (q y).property)
  let p : F →+ F := c • f
  have h1 : p 1 = c := by
    change c * (q 1 : F) = c
    rw [hq, Subfield.coe_one, mul_one]
  refine ⟨p, h1 ▸ hc, h1 ▸ hc', fun x hx => hp (f x) ⟨_, hx, rfl⟩, fun a ha x => ?_⟩
  let a' : L := ⟨a, Subfield.subset_closure ha⟩
  change c * (q (a' • x) : F) = a * (c * (q x : F))
  rw [map_smul, smul_eq_mul, Subfield.coe_mul, mul_left_comm]

variable {R F : Type*} [CommRing R] [Field F]
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

private lemma split_int (f : R →+* F) (hf : Function.Injective f)
    (A : Matrix J I R) (B : Matrix I J F)
    (S : Subring R) (hA : ∀ i j, A i j ∈ S)
    (h : A.map f * B = 1) :
    ∃ c ∈ S, c ≠ (0 : R) ∧
      ∃ B' : Matrix I J R, A * B' = c • (1 : Matrix J J R) ∧
        (∀ i j, B' i j ∈ S) ∧ (∀ i j, B i j = 0 → B' i j = 0) := by
  obtain ⟨p,⟨c,hc,hcp⟩,hc',hp,hp'⟩ := project (S.map f)
    (Set.range (fun ij : I × J => B ij.1 ij.2)) (Set.finite_range _)
  have (i : I) (j : J) : ∃ y ∈ S, f y = p (B i j) :=
    hp _ ⟨(i,j),rfl⟩
  choose B' hB' hB using this
  refine ⟨c,hc,by rintro rfl; exact hc' (hcp.symm.trans f.map_zero), Matrix.of B', ?_, hB', ?_⟩
  · ext i j
    apply hf
    calc
      _ = p ((A.map f * B) i j) := by
        rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, map_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Matrix.map_apply, map_mul, Matrix.of_apply, hB, hp' _ ⟨_,hA i k,rfl⟩]
      _ = _ := by
        rw [h, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.one_apply]
        split
        · rw [mul_one, hcp]
        · rw [mul_zero, map_zero, map_zero]
  · intro i j hij
    apply hf
    rw [Matrix.of_apply, hB, hij, map_zero, map_zero]

end Clear

variable {ι : Type*} {u : Ultrafilter ι}

lemma glow_injective (u : Ultrafilter ι) : Function.Injective (glow u) := by
  intro x y h
  induction x using Germ.inductionOn
  induction y using Germ.inductionOn
  exact Germ.coe_eq.mpr ((Germ.coe_eq.mp h).mono (fun _ e => Int.cast_injective (α := ℂ) e))

namespace Profile

variable {K S : LogScale u}
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {X : Profile u I} {Y : Profile u J} {M : Matrix J I (UltraGerm u ℤ)}

lemma Surj.integral_split (h : X.Surj K S Y M) :
    ∃ c : UltraGerm u ℤ, K.log.Sub c ∧ c ≠ 0 ∧
      ∃ P : Matrix I J (UltraGerm u ℤ), M * P = c • (1 : Matrix J J (UltraGerm u ℤ)) ∧
        K.log.All .sub P ∧ PreservesWeights Y.wt X.wt P := by
  obtain ⟨B,hB,-,hw,-⟩ := h.dorm_split
  obtain ⟨c,hc,hc',P,hP,hb,hp⟩ := split_int (glow u) (glow_injective _) M B
    K.log.subRing h.bound hB
  exact ⟨c,hc,hc',P,hP,hb,fun i j hj => hp i j (hw hj)⟩

lemma Inj.integral_split (h : X.Inj K S Y M) :
    ∃ c : UltraGerm u ℤ, K.log.Sub c ∧ c ≠ 0 ∧
      ∃ P : Matrix I J (UltraGerm u ℤ), P * M = c • (1 : Matrix I I (UltraGerm u ℤ)) ∧
        K.log.All .sub P ∧ PreservesWeights Y.wt X.wt P := by
  obtain ⟨B,hB,-,hw,-⟩ := h.dorm_split
  obtain ⟨c,hc,hc',P,hP,hb,hp⟩ := split_int (glow u) (glow_injective _) M.transpose B.transpose
    K.log.subRing (fun i j => h.bound j i)
    (by
      change (M.map (glow u)).transpose * B.transpose = 1
      rw [← Matrix.transpose_mul, hB, Matrix.transpose_one])
  refine ⟨c,hc,hc',P.transpose,?_,fun i j => hb j i,fun i j hj => hp j i (hw hj)⟩
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
    Matrix.transpose_one] using congrArg Matrix.transpose hP

end Profile

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
