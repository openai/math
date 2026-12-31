module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBank
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectSwap
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Operations on step credit

Closure properties needed to build masks.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.stepBank

open Filter Topology
open scoped Ac

variable {I : Type} {U : UFrame I} {A : I → Ac.{0}}
  [∀ i, Tensor (A i)] [∀ i, Abel (A i)] [∀ i, Measured (A i)]
  [∀ i, TensorMeasured (A i)] [Serre.Available.{0}]

variable {X X' Y Y' : (U.ranked A).cat} {V W : Sb (X ⊗ₒ Y)} {e d : ℝ}

lemma mono (h : stepBank U A V e) (le : e ≤ d) : stepBank U A V d :=
  fun _ eq _ lt => h _ eq _ (le.trans_lt lt)

lemma nonneg (h : stepBank U A V e) : 0 ≤ e := by
  obtain ⟨w, rfl⟩ := (U.ranked A).sub_surjective _ V
  exact le_of_forall_gt_imp_ge_of_dense fun d lt => (h w rfl d lt).exists.choose_spec.nonneg

lemma tight (h : ∀ d > e, stepBank U A V d) : stepBank U A V e := by
  intro w hw d lt
  obtain ⟨_, a, b⟩ := exists_between lt
  exact h _ a w hw d b

lemma near {w : ∀ i, Sb (X.rep i ⊗ₒ Y.rep i)}
    (h : ∀ r > e, ∀ᶠ i in U.f, RectApprox (w i) r)
    (le : dist V ((U.ranked A).sub (X ⊗ₒ Y) w) ≤ d) :
    stepBank U A V (d+e) := by
  intro v hv k lt
  subst V
  obtain ⟨r, er, rk⟩ := exists_between (lt_sub_iff_add_lt'.mpr lt)
  have l : d < k - r := by linarith
  rw [Sb.dist_eq] at le
  have tr := (U.ranked_transfers A).sbDist (X ⊗ₒ Y) v w
  filter_upwards [h _ er, tr.eventually_le_const (le.trans_lt l)] with i good small
  simpa using good.change small

lemma of_rep (w : ∀ i, Sb (X.rep i ⊗ₒ Y.rep i))
    (h : ∀ r > e, ∀ᶠ i in U.f, RectApprox (w i) r) :
    stepBank U A ((U.ranked A).sub (X ⊗ₒ Y) w) e := by
  rw [← zero_add e]
  exact near h (dist_self _).le


lemma change (h : stepBank U A W e) (le : dist V W ≤ d) :
    stepBank U A V (d+e) := by
  obtain ⟨w, rfl⟩ := (U.ranked A).sub_surjective _ W
  exact near (h w rfl) le

lemma top : stepBank U A (⊤ : Sb (X ⊗ₒ Y)) 0 := by
  rw [← (U.ranked A).sub_top]
  exact of_rep (fun _ => ⊤) fun _ lt =>
    Eventually.of_forall fun _ => Rect.top.approx.mono lt.le

lemma inf (h : stepBank U A V e) (k : stepBank U A W d) :
    stepBank U A (V ⊓ W) (e+d) := by
  obtain ⟨v, rfl⟩ := (U.ranked A).sub_surjective _ V
  obtain ⟨w, rfl⟩ := (U.ranked A).sub_surjective _ W
  rw [← ULPlan.sub_inf]
  apply of_rep
  intro r lt
  obtain ⟨s, sa, sb⟩ := exists_between (lt_sub_iff_add_lt.mpr lt)
  filter_upwards [h v rfl _ sa, k w rfl (r-s) (by linarith)] with i a b
  simpa using a.inf b

lemma inf_zero (h : stepBank U A V 0) (k : stepBank U A W 0) :
    stepBank U A (V ⊓ W) 0 := by
  simpa using h.inf k

lemma bot : stepBank U A (⊥ : Sb (X ⊗ₒ Y)) 0 := by
  rw [← (U.ranked A).sub_bot]
  exact of_rep (fun _ => ⊥) fun _ lt =>
    Eventually.of_forall fun _ => Rect.bot.approx.mono lt.le

lemma sup (h : stepBank U A V e) (k : stepBank U A W d) :
    stepBank U A (V ⊔ W) (e+d) := by
  obtain ⟨v, rfl⟩ := (U.ranked A).sub_surjective _ V
  obtain ⟨w, rfl⟩ := (U.ranked A).sub_surjective _ W
  rw [← ULPlan.sub_sup]
  apply of_rep
  intro r lt
  obtain ⟨s, sa, sb⟩ := exists_between (lt_sub_iff_add_lt.mpr lt)
  filter_upwards [h v rfl _ sa, k w rfl (r-s) (by linarith)] with i a b
  simpa using a.sup b

lemma sup_zero (h : stepBank U A V 0) (k : stepBank U A W 0) :
    stepBank U A (V ⊔ W) 0 := by
  simpa using h.sup k

lemma pullRaw (h : stepBank U A V e)
    (f : ∀ i, Mor (X'.rep i) (X.rep i)) (g : ∀ i, Mor (Y'.rep i) (Y.rep i)) :
    stepBank U A ((((U.ranked A).map X' X f) ⊗ₐ ((U.ranked A).map Y' Y g)).pull V) e := by
  obtain ⟨v, rfl⟩ := (U.ranked A).sub_surjective _ V
  rw [← ULPlan.map_tensor, ← ULPlan.sub_pull]
  apply of_rep
  intro d lt
  filter_upwards [h v rfl d lt] with i good
  exact good.pull _ _

lemma pushRaw (h : stepBank U A V e)
    (f : ∀ i, Mor (X.rep i) (X'.rep i)) (g : ∀ i, Mor (Y.rep i) (Y'.rep i)) :
    stepBank U A ((((U.ranked A).map X X' f) ⊗ₐ ((U.ranked A).map Y Y' g)).push V) e := by
  obtain ⟨v, rfl⟩ := (U.ranked A).sub_surjective _ V
  rw [← ULPlan.map_tensor, ← ULPlan.sub_push]
  apply of_rep
  intro d lt
  filter_upwards [h v rfl d lt] with i good
  exact good.push _ _

lemma pull (h : stepBank U A V e) (f : Mor X' X) (g : Mor Y' Y) :
    stepBank U A ((f ⊗ₐ g).pull V) e := by
  obtain ⟨_, s, f', hs, ef⟩ := (U.ranked A).roof f
  obtain ⟨_, t, g', ht, eg⟩ := (U.ranked A).roof g
  have k := (h.pullRaw f' g').pushRaw s t
  rw [← ef, ← eg, tMap_seq, Mor.seq_pull] at k
  have epi : ((U.ranked A).map _ _ s ⊗ₐ (U.ranked A).map _ _ t).Epic :=
    (hs.iso.tensor ht.iso).hom_epic
  rwa [epi.push_pull] at k

lemma push (h : stepBank U A V e) (f : Mor X X') (g : Mor Y Y') :
    stepBank U A ((f ⊗ₐ g).push V) e := by
  obtain ⟨_, s, f', hs, ef⟩ := (U.ranked A).roof f
  obtain ⟨_, t, g', ht, eg⟩ := (U.ranked A).roof g
  have k := (h.pullRaw s t).pushRaw f' g'
  rw [← ef, ← eg, tMap_seq, Mor.seq_push] at k
  have epi : ((U.ranked A).map _ _ s ⊗ₐ (U.ranked A).map _ _ t).Epic :=
    (hs.iso.tensor ht.iso).hom_epic
  rwa [epi.push_pull] at k

lemma swap (h : stepBank U A V e) : stepBank U A ((tBraid X Y).hom.push V) e := by
  obtain ⟨v, rfl⟩ := (U.ranked A).sub_surjective _ V
  rw [← (U.ranked A).map_tBraid_hom, ← ULPlan.sub_push]
  apply of_rep
  intro d lt
  filter_upwards [h v rfl d lt] with i good
  exact good.swap

lemma swap_pull (h : stepBank U A V e) : stepBank U A ((tBraid Y X).hom.pull V) e := by
  rw [IsoA.pull_eq_push, tBraid_inv]
  exact h.swap

lemma of_rect (h : Rect V) : stepBank U A V 0 := by
  induction h with
  | top => exact top
  | bot => exact bot
  | sup _ _ a b => exact a.sup_zero b
  | inf _ _ a b => exact a.inf_zero b
  | push _ _ _ ih => exact ih.push _ _
  | pull _ _ _ ih => exact ih.pull _ _

variable {ι : Type*} {w : ι → Sb (X ⊗ₒ Y)}

lemma of_limit {l : Filter ι} [l.NeBot] {r : ι → ℝ}
    (hw : Tendsto w l (𝓝 W)) (hr : Tendsto r l (𝓝 e))
    (h : ∀ᶠ i in l, stepBank U A (w i) (r i)) :
    stepBank U A W e := by
  apply tight
  intro d lt
  have near : Tendsto (fun i => dist W (w i) + r i) l (𝓝 e) := by
    simpa using ((tendsto_const_nhds (x := W)).dist hw).add hr
  obtain ⟨i, hi, le⟩ := (h.and (near.eventually_le_const lt)).exists
  exact (hi.change le_rfl).mono le

variable [LengthComplete (U.ranked A).cat]

open scoped RankMetric

lemma iInf_zero (h : ∀ i, stepBank U A (w i) 0) : stepBank U A (⨅ i, w i) 0 := by
  rw [iInf_eq_iInf_finset]
  simp_rw [← Finset.inf_eq_iInf]
  apply of_limit (tendsto_atTop_iInf (fun _ _ le => Finset.inf_mono le)) tendsto_const_nhds
  refine Eventually.of_forall fun s => ?_
  exact Finset.inf_induction (p := fun v => stepBank U A v 0) (f := w) top
    (fun _ a _ b => a.inf_zero b) (fun i _ => h i)

lemma iSup_zero (h : ∀ i, stepBank U A (w i) 0) : stepBank U A (⨆ i, w i) 0 := by
  rw [iSup_eq_iSup_finset]
  simp_rw [← Finset.sup_eq_iSup]
  apply of_limit (tendsto_atTop_iSup (fun _ _ le => Finset.sup_mono le)) tendsto_const_nhds
  refine Eventually.of_forall fun s => ?_
  exact Finset.sup_induction (p := fun v => stepBank U A v 0) (f := w) bot
    (fun _ a _ b => a.sup_zero b) (fun i _ => h i)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.stepBank
