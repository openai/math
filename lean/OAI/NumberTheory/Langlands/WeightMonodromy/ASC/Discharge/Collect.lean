module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge.Return
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge.Cash
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.ERealIntegral
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Return via quotes, tills and passive majorants
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge

open GaloisReciprocity
open scoped NNReal

@[expose] public def SuperLaw : Prop :=
  ∀ {S : Static} {X : Screen S} {A : Alphabet}
    (D : Degree (X.Cut A)) (F G : X.Flag A), F.Bounded → G.Bounded →
    D.lovasz F + D.lovasz G ≤ D.lovasz (F.toScore + G.toScore)

section

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Extend a majorant by Lovász layers. -/
theorem nonneg_majorant (d : Degree L) (W : Score2 L)
    (h : ∀ x, d x ≤ ↑(W.pair (.ind x)))
    (U : Score2 L) (hu : Score.constant 0 ≤ U.toScore) :
    d.lovasz U ≤ ↑(U.pair W) := by
  obtain ⟨hi,he⟩ := W.l2.pair_by_layer U.l2
  rw [Score.pair_comm, he, ← eIntegral_coe hi]
  apply eIntegral_mono
  intro t
  simp only [Degree.layer, Score.pairLayer]
  split
  · rename_i ht
    have e : U.ge t = ⊤ := top_unique (by simpa [ht] using hu t)

    rw [e, EReal.sub_self (d.ne_top _) d.top_ne_bot, Score.pair_ind_top, sub_self, EReal.coe_zero]
  · rw [sub_zero, sub_zero]
    exact h _

theorem range_majorant (d : Degree L) (W : Score2 L)
    (h : ∀ x, d x ≤ ↑(W.pair (.ind x))) (r : ℝ) (hr : d.total = r + W.mean)
    (U : Score2 L) (M : ℝ) (hu : U.InRange (-M) M) :
    d.lovasz U + ↑(M*r) ≤ ↑(U.pair W) := by
  have nn : Score.constant 0 ≤ (U.addConst M).toScore := by
    simpa using (hu.addConst M).1
  have h₁ := nonneg_majorant d W h (U.addConst M) nn
  rw [Score2.toScore_addConst, d.lovasz_addConst (d.admissible_of_bounded ⟨_,_,hu⟩),
      Score.addConst_eq_add, add_comm U.toScore, hr, mul_add, EReal.coe_add] at h₁
  have hp : (Score.constant M + U.toScore).pair W = M * W.mean + U.pair W := by
    rw [← Score.constant_pair]
    exact plus_pair U W M
  rw [← add_assoc, hp, add_comm (_ * _), EReal.coe_add] at h₁
  exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp h₁

end

variable {S : Static} {X : Screen S} {I : Type} [Fintype I] {Y : I → Screen S}
  {A : Alphabet}
  {D : Degree (X.Cut A)} {b : ∀ i, Beam X (Y i)}
  {F : ∀ i, (Y i).Flag A} {G : X.Flag A}

theorem Pays.scale (r : ℝ≥0) {t : ℝ} (hp : Pays D b t) : Pays (r • D) b (r*t) := by
  intro x y
  have h := mul_le_mul_of_nonneg_left (hp x y) (EReal.coe_nonneg.mpr (show (0 : ℝ) ≤ r from r.2))
  simp only [EReal.left_distrib_of_nonneg_of_ne_top
    (EReal.coe_nonneg.mpr (show (0 : ℝ) ≤ r from r.2)) (EReal.coe_ne_top _)] at h
  rw [mul_assoc, EReal.coe_mul]
  exact h

theorem collect (superLaw : SuperLaw) (r : ℝ≥0)
    {d} (hd : Till (r • D) b F d) {U v} (h : Quote D b r G F U v) :
    ∃ M : ℝ, U.InRange (-M) M ∧
      ↑(v - U.pair G) ≤ d.lovasz U + ↑(M * (r • D).total) := by
  induction h with
  | @single U M fee v hb ht hv =>
    refine ⟨M,hb,?_⟩
    rw [hd.lovasz U ⟨_,_,hb⟩, add_right_comm]
    have ht' := mul_le_mul_of_nonneg_left ht (EReal.coe_nonneg.mpr (show (0 : ℝ) ≤ r from r.2))
    rw [← EReal.coe_mul, EReal.left_distrib_of_nonneg_of_ne_top
      (EReal.coe_nonneg.mpr (show (0 : ℝ) ≤ r from r.2)) (EReal.coe_ne_top _), ← Degree.lovasz_smul,
      ← EReal.coe_mul, mul_left_comm, ← Degree.total_smul] at ht'
    refine le_trans ?_ (add_le_add_left ht' _)
    rw [← EReal.coe_add]
    exact EReal.coe_le_coe (by linarith)

  | @add U V v w _ _ ih jh =>
    obtain ⟨M,b₁,h₁⟩ := ih
    obtain ⟨N,b₂,h₂⟩ := jh
    refine ⟨M+N,?_,?_⟩
    · rw [neg_add]
      exact b₁.add b₂
    have hdu := superLaw d U V ⟨_,_,b₁⟩ ⟨_,_,b₂⟩
    have hpu := Score.pair_add_le U.l2 V.l2 G.l2
    refine le_trans ?_ (add_le_add_left hdu _)
    rw [add_mul, EReal.coe_add, add_add_add_comm]
    refine le_trans ?_ (add_le_add h₁ h₂)
    rw [← EReal.coe_add, Score2.toScore_add]
    exact EReal.coe_le_coe (by linarith)

public theorem return_bound (superLaw : SuperLaw) : API := by
  intro S X I _ Y A B D p b t R ht hR safe hr pays
    G F T Z W hf ht' joint loc U v quote
  let r : ℝ≥0 := ⟨2*R/t, by positivity⟩
  have hp : Pays (r • D) b (2*R) := by
    have h := pays.scale r
    rwa [show (r:ℝ) * t = 2*R from div_mul_cancel₀ _ ht.ne'] at h
  have sf : Safe (r • D) p := fun z x h =>
    mul_le_mul_of_nonneg_left (safe z x h) (EReal.coe_nonneg.mpr r.2)
  obtain ⟨d,hd⟩ := exists_till hR.le hp hr hf
  obtain ⟨e,he⟩ := exists_till hR.le hp hr ht'
  obtain ⟨M,hu,hv⟩ := collect superLaw r hd quote
  let W' := X.play (S.run p W)
  let gap := ∑ i, (((b i).flag U).pair (F i) - ((b i).flag U).pair (T i))
  have change : d.lovasz U = e.lovasz U + ↑gap := by
    have hb : U.Bounded := ⟨_,_,hu⟩
    rw [hd.lovasz U hb, he.lovasz U hb, add_assoc, ← EReal.coe_add]
    unfold gap
    rw [Finset.sum_sub_distrib, add_sub_cancel]
  rw [change, add_right_comm] at hv
  have h₂ : e.lovasz U + ↑(M * (r • D).total) ≤ ↑(U.pair W') :=
    range_majorant e W' (he.majorant sf hr loc joint) _ (he.mean hr loc joint) U M hu
  have h₃ := hv.trans (add_le_add_left h₂ _)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h₃

  have h₄ : U.pair G + U.pair W' ≤ U.pair (G + W') := by
    rw [Score.pair_comm U.toScore G, Score.pair_comm U.toScore W',
      Score.pair_comm U.toScore _]
    exact Score.pair_add_le G.l2 W'.l2 U.l2
  have h₅ := (le_abs_self _).trans (abs_pairing_le U (G + W'))
  rw [Score2.pairing_eq, Score2.toScore_add] at h₅
  change v ≤ dist U 0 * dist (G + W') 0 + gap
  linarith

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge
