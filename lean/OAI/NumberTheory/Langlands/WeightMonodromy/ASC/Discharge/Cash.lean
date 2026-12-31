module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge.Local
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.ERealIntegral

/-!
# Till existence

Converting fees into score payoff. Each beam contributes a bounded
Lipschitz reward, supermodular up to beam gain.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge

open Langlands

open Langlands.GaloisReciprocity _root_.MeasureTheory

section

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

private theorem increment_mono {F G : Score2 L} (h : F ≤ G) {x y : L} (hxy : x ≤ y) :
    F.pair (.ind y) - F.pair (.ind x) ≤ G.pair (.ind y) - G.pair (.ind x) := by
  apply increment_less hxy
  intro t
  rw [Score.ge_slice, Score.ge_slice, RankIcc.le_def, RankIcc.val_cut, RankIcc.val_cut]
  exact sup_le_sup (inf_le_inf (h t) le_rfl) le_rfl

private theorem increment_bound {F : Score2 L} {R : ℝ}
    (hf : F.InRange (-R) R) {x y : L} (hxy : x ≤ y) :
    |F.pair (.ind y) - F.pair (.ind x)| ≤ R * (rk y - rk x) := by
  rw [abs_le, ← neg_mul, mul_sub, mul_sub]
  constructor
  · simpa using increment_mono (F := Score2.constant (-R)) (G := F) hf.1 hxy
  · simpa using increment_mono (F := F) (G := Score2.constant R) hf.2 hxy

end

section

variable {S : Static} {X Y : Screen S} {A : Alphabet}
  (b : Beam X Y) (hr : ∀ x : X.Cut A, rk (b.cut x) = rk x)
  {F : Y.Flag A} {R : ℝ}

include hr

private theorem reward_bound (hf : F.InRange (-R) R) (x y : X.Cut A) :
    |F.pair (.ind (b.cut x)) - F.pair (.ind (b.cut y))| ≤ R * rdist x y := by
  apply (abs_sub_le _ (F.pair (.ind (b.cut (x ⊓ y)))) _).trans
  rw [abs_sub_comm _ (F.pair (.ind (b.cut y))), rdist, gap, gap, inf_comm y x, mul_add]
  exact add_le_add
    (by simpa only [hr] using
      increment_bound hf (b.monotone (inf_le_left (a := x) (b := y))))
    (by simpa only [hr] using
      increment_bound hf (b.monotone (inf_le_right (a := x) (b := y))))

private theorem reward_super (hf : F.InRange (-R) R) (x y : X.Cut A) :
    F.pair (.ind (b.cut x)) + F.pair (.ind (b.cut y)) ≤
      F.pair (.ind (b.cut (x ⊔ y))) + F.pair (.ind (b.cut (x ⊓ y))) +
        2*R * b.gain x y := by
  apply (Score.supermodular_pair_ind F.l2.l1 _ _).trans
  have hs : b.cut x ⊔ b.cut y ≤ b.cut (x ⊔ y) :=
    sup_le (b.monotone le_sup_left) (b.monotone le_sup_right)
  have hi : b.cut (x ⊓ y) ≤ b.cut x ⊓ b.cut y :=
    le_inf (b.monotone inf_le_left) (b.monotone inf_le_right)
  have e : rk (b.cut (x ⊔ y)) - rk (b.cut x ⊔ b.cut y) = b.gain x y := by
    have h := rk_sup_add_rk_inf (b.cut x) (b.cut y)
    rw [hr, hr] at h
    rw [hr, Beam.gain, hr]
    linarith [rk_sup_add_rk_inf x y]
  have h₁ := (abs_le.mp (increment_bound hf hs)).1
  have h₂ := (abs_le.mp (increment_bound hf hi)).2
  rw [e, Beam.gain] at h₁
  rw [Beam.gain]
  linarith

end

variable {S : Static} {X : Screen S} {I : Type} [Fintype I] {Y : I → Screen S}
  {A : Alphabet} {D : Degree (X.Cut A)} {b : ∀ i, Beam X (Y i)}
  {F : ∀ i, (Y i).Flag A} {R : ℝ}

private theorem exists_degree (hR : 0 ≤ R) (hp : Pays D b (2*R)) (hr : ExactRanks b A)
    (hf : ∀ i, (F i).InRange (-R) R) :
    ∃ d : Degree (X.Cut A), ∀ x, d x = D x + ↑(∑ i, (F i).pair (.ind ((b i).cut x))) := by
  let g (i : I) (x : X.Cut A) := (F i).pair (.ind ((b i).cut x))
  let f (x : X.Cut A) := ∑ i, g i x
  refine ⟨{
    toFun := fun x => D x + ↑(f x)
    bot := by simp [f,g]
    top_ne_bot := EReal.add_ne_bot_iff.mpr ⟨D.top_ne_bot, EReal.coe_ne_bot _⟩
    bounded := ?_
    supermod := ?_
    usc := ?_
    }, fun _ => rfl⟩
  · obtain ⟨C,hC⟩ := D.bounded
    refine ⟨C + ∑ _i : I, R * rk (⊤ : X.Cut A), ?_⟩
    intro x
    rw [EReal.coe_add]
    refine add_le_add (hC x) (EReal.coe_le_coe (Finset.sum_le_sum ?_))
    intro i _
    have h := (le_abs_self _).trans (reward_bound _ (hr i) (hf i) x ⊥)
    simp [rdist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (rk_mono le_top) hR)

  · intro x y
    have bound : f x + f y ≤ 2*R * (∑ i, (b i).gain x y) + (f (x ⊔ y) + f (x ⊓ y)) := by
      rw [add_comm (_ * _)]
      simp only [f, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => reward_super _ (hr i) (hf i) x y
    dsimp only
    rw [add_add_add_comm, ← EReal.coe_add]
    apply (add_le_add_right (EReal.coe_le_coe bound) _).trans
    rw [EReal.coe_add, ← add_assoc]
    apply (add_le_add_left (hp x y) _).trans
    rw [EReal.coe_add, add_add_add_comm]
  · let := Ranked.metricSpace (X.Cut A)
    have cg (i : I) : Continuous (g i) := by
      suffices LipschitzWith ⟨R,hR⟩ (g i) from this.continuous
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq]
      exact reward_bound _ (hr i) (hf i) x y
    have cf : Continuous f := continuous_finsetSum _ (fun i _ => cg i)
    have ce := continuous_coe_real_ereal.comp cf
    exact D.usc.add' ce.upperSemicontinuous fun x => EReal.continuousAt_add
      (.inl (D.ne_top x)) (.inr (EReal.coe_ne_top _))

theorem exists_till (hR : 0 ≤ R) (hp : Pays D b (2*R)) (hr : ExactRanks b A)
    (hf : ∀ i, (F i).InRange (-R) R) :
    ∃ d, Till D b F d := by
  obtain ⟨d,hd⟩ := exists_degree hR hp hr hf
  refine ⟨d,hd,?_⟩
  intro U hu
  let f i := (F i).pairLayer ((b i).flag U)
  have hfi i : Integrable (f i) := ((F i).l2.pair_by_layer ((b i).flag U).l2).1
  have hsum : Integrable (fun t => ∑ i, f i t) := integrable_finsetSum _ (fun i _ => hfi i)
  have hl (t) : d.layer U t = D.layer U t + ↑(∑ i, f i t) := by
    simp only [Degree.layer, hd, Beam.cut_top, Score.pair_ind_top,
      f, Score.pairLayer, Beam.ge_flag, Finset.sum_sub_distrib]
    split
    · rw [EReal.coe_sub]
      exact EReal.add_sub_add_comm (.inl D.top_ne_bot) (.inl (D.ne_top _))
    · simp
  rw [Degree.lovasz, Degree.lovasz, funext hl,
    eIntegral_add (D.admissible_of_bounded hu) hsum.upperIntegrable,
    eIntegral_coe hsum, integral_finsetSum _ (fun i _ => hfi i)]
  suffices (∑ i, ∫ t, f i t) = (∑ i, ((b i).flag U).pair (F i)) by rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Score.pair_comm]
  exact ((F i).l2.pair_by_layer ((b i).flag U).l2).2.symm

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge
