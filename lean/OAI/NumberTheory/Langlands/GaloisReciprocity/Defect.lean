module

public import OAI.NumberTheory.Langlands.FlagOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.Charged
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.Pay
import OAI.NumberTheory.Langlands.ERealIntegral
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
import OAI.NumberTheory.Langlands.LovaszConcave
import OAI.NumberTheory.Langlands.PiScoreSpace
import OAI.NumberTheory.Langlands.DegreeAlgebra
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.PairD1
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps

/-!
# Defect of transmission of addition

Take a product degree, adjoining the beam outputs as independent variables.
Penalize distance of output from transmitted input:
```
  D'(x,z) = D(x) - ∑ w i · rdist (b\_i x) (z i) / 2 .
```

Because gains are charged to degree, this is a supermodular degree.
Thus Lovász superadditivity pays even for d₁ addition defects (§72.7),
by simply computing product Lovász on products. No score sorting
quantitative error estimate beyond the one standard superadditivity lemma.
-/

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Combinatorics.Langlands Langlands

variable {S : Static} {A : Alphabet} {ι : Type*}

private theorem defect {X Y : Screen S} {b : Beam X Y} (hm : b.Mod)
    (x y : X.Cut A) (u v : Y.Cut A) :
    rdist (b.cut (x ⊔ y)) (u ⊔ v) + rdist (b.cut (x ⊓ y)) (u ⊓ v) ≤
      rdist (b.cut x) u + rdist (b.cut y) v + 2 * b.gain x y := by
  have hp : b.cut x ⊔ b.cut y ≤ b.cut (x ⊔ y) := sup_le
    (b.monotone le_sup_left) (b.monotone le_sup_right)
  have hq : b.cut (x ⊓ y) ≤ b.cut x ⊓ b.cut y := le_inf
    (b.monotone inf_le_left) (b.monotone inf_le_right)
  have h := hm A x y
  simp only [Beam.lip_apply] at h
  apply (add_le_add (rdist_triangle _ (b.cut x ⊔ b.cut y) _)
    (rdist_triangle _ (b.cut x ⊓ b.cut y) _)).trans
  rw [rdist_comm (b.cut (x ⊔ y)), rdist_of_le hp, rdist_of_le hq]
  unfold Beam.gain
  linarith only [rdist_sup_add_rdist_inf (b.cut x) (b.cut y) u v, h,
    rk_sup_add_rk_inf (b.cut x) (b.cut y)]

variable [Fintype ι] {X : Option ι → Screen S} (D : Degree ((X none).Cut A))
  (b : ∀ i, Beam (X none) (X (some i))) (w : ι → ℝ)

private def debit (x : ∀ j, (X j).Cut A) : ℝ :=
  -(∑ i, w i * rdist ((b i).cut (x none)) (x (some i))) / 2

private theorem debit_nonpos (hw : ∀ i, 0 ≤ w i) (x : ∀ j, (X j).Cut A) : debit b w x ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (rdist_nonneg ..))) (by norm_num)

private theorem debit_submod (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, (b i).Mod)
    (x y : ∀ j, (X j).Cut A) :
    debit b w x + debit b w y ≤ debit b w (x ⊔ y) + debit b w (x ⊓ y) +
      ∑ i, w i * (b i).gain (x none) (y none) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (defect (hm i) (x none) (y none) (x _) (y _)) (hw i)
  simp only [mul_add, mul_left_comm _ (2:ℝ), Finset.sum_add_distrib, ← Finset.mul_sum] at h
  simp only [debit, Pi.sup_apply, Pi.inf_apply]
  linarith only [h]

private def extension (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, (b i).Mod)
    (h : ∀ x y, D x + D y + ↑(∑ i, w i * (b i).gain x y : ℝ) ≤ D (x ⊔ y) + D (x ⊓ y)) :
    Degree (∀ j, (X j).Cut A) where
  toFun x := D (x none) + ↑(debit b w x)
  bot := by simp [debit]
  top_ne_bot := by simp [debit]
  bounded := by
    obtain ⟨u, hu⟩ := D.bounded
    exact ⟨u, fun x => (add_le_add (hu _) (EReal.coe_nonpos.mpr (debit_nonpos b w hw _))).trans_eq
      (add_zero _)⟩
  supermod x y := by
    rw [add_add_add_comm, add_add_add_comm (D ((x ⊔ y) none))]
    have c := debit_submod b w hw hm x y
    rw [add_comm _ (∑ i, _)] at c
    replace c := EReal.coe_le_coe_iff.mpr c
    simp only [EReal.coe_add] at c
    apply (add_le_add le_rfl c).trans
    rw [← add_assoc]
    exact add_le_add (h _ _) le_rfl
  usc := by
    let := Ranked.metricSpace ((X none).Cut A)
    let := Ranked.metricSpace (∀ j, (X j).Cut A)
    have e : Continuous fun x : ∀ j, (X j).Cut A => x none :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun x y =>
        (rdist_apply_le x y none).trans_eq (one_mul _).symm).continuous
    have d : Continuous (debit b w (A := A)) := by
      apply Continuous.div_const
      apply Continuous.neg
      apply continuous_finsetSum
      intro i _
      apply continuous_const.mul
      let := Ranked.metricSpace ((X (some i)).Cut A)
      have p : Continuous fun x : ∀ j, (X j).Cut A => x (some i) :=
        (LipschitzWith.of_dist_le_mul (K := 1) fun x y =>
          (rdist_apply_le x y (some i)).trans_eq (one_mul _).symm).continuous
      obtain ⟨c, hc, hc'⟩ := (b i).bound A
      have e' : Continuous ((b i).cut (A := A)) :=
        (LipschitzWith.of_dist_le_mul (K := ⟨c,hc⟩) (((b i).lip A).rdist_le hc')).continuous
      exact (e'.comp e).dist p
    exact (D.usc.comp e).add' (continuous_coe_real_ereal.comp d).upperSemicontinuous
      fun _ => EReal.continuousAt_add (by simp) (by simp)

private theorem lovasz_extension (hw hm h) (F : Score2 (∀ j, (X j).Cut A))
    (hF : (F.coord none).Bounded) :
    (extension D b w hw hm h).lovasz F = D.lovasz (F.coord none) +
      ↑((-(∑ i, w i * (((b i).flag (F.coord none)).d1 (F.coord (some i))))) / 2 : ℝ) := by
  let p (i : ι) (t : ℝ) := rdist (((b i).flag (F.coord none)).ge t) ((F.coord (some i)).ge t)
  have hp (i : ι) : Integrable (fun t => w i * p i t) :=
    (Score.integrable_rdist_ge (Score2.l2 _).l1 (Score2.l2 _).l1).const_mul _
  let q (t : ℝ) := -(∑ i, w i * p i t) / 2
  have hq : Integrable q := (integrable_finsetSum _ (fun i _ => hp i)).neg.div_const _
  have e : (extension D b w hw hm h).layer F =
      fun t => D.layer (F.coord none) t + ↑(q t) := by
    have top : extension D b w hw hm h ⊤ = D ⊤ := by simp [extension, debit]
    ext t
    unfold Degree.layer
    rw [top, sub_eq_add_neg, sub_eq_add_neg]
    exact add_right_comm (D _) (↑(q t)) _
  rw [Degree.lovasz, e, eIntegral_add (D.admissible_of_bounded hF) hq.upperIntegrable,
    eIntegral_coe hq]
  congr 2
  simp only [q, integral_div, integral_neg, integral_finsetSum _ (fun i _ => hp i),
    integral_const_mul, Score.d1_eq_integral]
  rfl

private theorem neg_superadd {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (D : Degree L) {F G : Score2 L} (hF : F.Bounded) (hG : G.Bounded) :
    -D.lovasz (F+G : Score2 L) ≤ -D.lovasz F + -D.lovasz G := by
  have hf := (D.admissible_of_bounded hF)
  have hg := (D.admissible_of_bounded hG)
  apply (EReal.neg_le_neg_iff.mpr (D.lovasz_superadd hF hG)).trans
  rw [EReal.neg_add (.inr hg.lovasz_ne_top) (.inl hf.lovasz_ne_top), sub_eq_add_neg]

private def graph (F : (X none).Flag A) : Score2 (∀ j, (X j).Cut A) :=
  Score2.pi fun
    | none => F
    | some i => (b i).flag F

private theorem graph_bounded {F : (X none).Flag A} (hF : F.Bounded) : (graph b F).Bounded := by
  obtain ⟨a,c,hF⟩ := hF
  refine ⟨a,c,(Score.inRange_iff_coord _).mpr ?_⟩
  rintro (_|i)
  · exact hF
  · exact (b i).flag_inRange hF

private theorem d1refl {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (F : Score L) : F.d1 F = 0 := by simp [Score.d1_eq_integral]

private theorem defect_add (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, (b i).Mod)
    (h : ∀ x y, D x + D y + ↑(∑ i, w i * (b i).gain x y : ℝ) ≤ D (x ⊔ y) + D (x ⊓ y))
    {F G : (X none).Flag A} (hF : F.Bounded) (hG : G.Bounded) :
    -D.lovasz (F+G : (X none).Flag A) +
      ↑((∑ i, w i * ((b i).flag (F+G)).d1 ((b i).flag F + (b i).flag G)) / 2 : ℝ)
      ≤ -D.lovasz F + -D.lovasz G := by
  have h' := neg_superadd (extension D b w hw hm h) (graph_bounded b hF) (graph_bounded b hG)
  rw [lovasz_extension, lovasz_extension, lovasz_extension] at h'
  · simp only [Score2.coord_add, graph, Score2.coord_pi, d1refl, mul_zero,
      Finset.sum_const_zero, neg_zero, zero_div, EReal.coe_zero, add_zero] at h'
    rw [neg_div, EReal.coe_neg, EReal.neg_add, sub_eq_add_neg, neg_neg] at h'
    · exact h'
    all_goals simp
  · exact hG
  · exact hF
  · rw [Score2.coord_add]
    exact Score.Bounded.add hF hG

end OAI.NumberTheory.Langlands.GaloisReciprocity

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {S : Static} {X : Screen S} {A : Alphabet} {ι : Type*} [Fintype ι]
  {Y : ι → Screen S} {b : ∀ i, Beam X (Y i)} {w : ι → ℝ} {D : Degree (X.Cut A)}

theorem Beam.neg_lovasz_add_le (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, (b i).Mod)
    (h : ∀ x y, D x + D y + ↑(∑ i, w i * (b i).gain x y : ℝ) ≤ D (x ⊔ y) + D (x ⊓ y))
    {F G : X.Flag A} (hF : F.Bounded) (hG : G.Bounded) :
    -D.lovasz (F+G : X.Flag A) +
      ↑((∑ i, w i * ((b i).flag (F+G)).d1 ((b i).flag F + (b i).flag G : (Y i).Flag A)) / 2 : ℝ)
      ≤ -D.lovasz F + -D.lovasz G :=
  defect_add (X := (·.elim X Y)) D b w hw hm h hF hG

theorem Fee.pay_add_le (p : Fee X) {F G : X.Flag A} (hF : F.Bounded) (hG : G.Bounded) :
    p.pay (F+G) ≤ p.pay F + p.pay G :=
  neg_superadd _ hF hG

theorem Fee.Charges.defect {p : Fee X} (h : p.Charges b w)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, (b i).Mod)
    {F G : X.Flag A} (hF : F.Bounded) (hG : G.Bounded) :
    p.pay (F+G) +
      ↑((∑ i, w i * ((b i).flag (F+G)).d1 ((b i).flag F + (b i).flag G : (Y i).Flag A)) / 2 : ℝ)
      ≤ p.pay F + p.pay G := by
  refine Beam.neg_lovasz_add_le hw hm (fun x y => ?_) hF hG
  apply EReal.neg_le_neg_iff.mp
  have l := h x y
  unfold Fee.bill at l
  rw [EReal.neg_add, EReal.neg_add, EReal.neg_add, sub_eq_add_neg, sub_eq_add_neg]
  · exact (EReal.le_sub_iff_add_le (.inl (by simp)) (.inl (by simp))).mpr l
  all_goals simp


theorem Fee.toll_add_le (p : Fee X) (R T : ℝ) {F G : X.Flag A}
    (hF : F.Bounded) (hG : G.Bounded) :
    p.toll (R+T) (F+G) ≤ p.toll R F + p.toll T G := by
  unfold Fee.toll
  rw [add_mul, EReal.coe_add, add_add_add_comm (p.pay F)]
  exact add_le_add (p.pay_add_le hF hG) le_rfl

theorem Fee.Charges.toll_defect {p : Fee X} (h : p.Charges b w)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, (b i).Mod) (R T : ℝ)
    {F G : X.Flag A} (hF : F.Bounded) (hG : G.Bounded) :
    p.toll (R+T) (F+G) +
      ↑((∑ i, w i * ((b i).flag (F+G)).d1 ((b i).flag F + (b i).flag G : (Y i).Flag A)) / 2 : ℝ)
      ≤ p.toll R F + p.toll T G := by
  unfold Fee.toll
  rw [add_right_comm, add_mul, EReal.coe_add, add_add_add_comm (p.pay F)]
  exact add_le_add (h.defect hw hm hF hG) le_rfl

private theorem dist_sq_le_d1 {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {F G : Score2 L} {M : ℝ} (hM : 0 ≤ M)
    (hf : F.InRange (-M) M) (hg : G.InRange (-M) M) :
    dist F G ^ 2 ≤ 2 * M * F.d1 G := by
  change F.d2 G ^ 2 ≤ _
  rw [Score.d2_sq F.l2 G.l2]
  linarith only [(abs_le.mp (F.abs_pair_sub_le_d1 G hM hf)).2,
    (abs_le.mp (F.abs_pair_sub_le_d1 G hM hg)).1, Score.pair_comm F.toScore G.toScore]

theorem Fee.Charges.defect_dist_sq {p : Fee X} (h : p.Charges b w)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, (b i).Mod)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    {F G : X.Flag A} (hf : F.InRange (-M) M) (hg : G.InRange (-N) N) :
    ↑(∑ i, w i * dist ((b i).flag (F+G)) ((b i).flag F + (b i).flag G) ^ 2) ≤
      ↑(4 * (M+N) : ℝ) * (p.toll M F + p.toll N G) := by
  have ht := h.toll_defect hw hm M N ⟨_,_,hf⟩ ⟨_,_,hg⟩
  have hr : (F+G : X.Flag A).InRange (-(M+N)) (M+N) := by
    rw [neg_add]
    exact hf.add hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (p.toll_nonneg hr)).trans ht) (EReal.coe_nonneg.mpr (by positivity)))
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff, show ∀ x, 4*(M+N)*(x/2) = 2*(M+N)*x from by
    intro x
    ring, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (2*_)]
  refine mul_le_mul_of_nonneg_left (dist_sq_le_d1 (add_nonneg hM hN)
    ((b i).flag_inRange hr) ?_) (hw i)
  rw [neg_add]
  exact ((b i).flag_inRange hf).add ((b i).flag_inRange hg)

end OAI.NumberTheory.Langlands.GaloisReciprocity
