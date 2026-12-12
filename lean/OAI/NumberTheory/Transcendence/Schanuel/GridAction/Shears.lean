module

public import OAI.NumberTheory.Transcendence.Schanuel.GridAction.Stabilization
public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.LinearAction

/-!
# Elementary shears

Finite permutations realize the differential of a shear, including for a
sequence of parameters converging to the prescribed matrix.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open OAI.Analysis.MatrixNorm

open Matrix Microstates Filter StateSpace Circuit
open scoped Topology

variable {ι κ : Type}

section Slant

variable [Fintype ι]

/-- Subtract matrix multiple of left block from right block. -/
def slant (M : Matrix κ ι ℂ) : Chart (ι ⊕ κ) (ι ⊕ κ) :=
  let e := Equiv.sumArrowEquivProdArrow _ _ _
  e.trans ((shear (fun v => M *ᵥ v)).trans e.symm)

lemma slant_apply (M : Matrix κ ι ℂ) (v) :
    slant M v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr - M *ᵥ (v ∘ Sum.inl)) := rfl

lemma drift_round {m : ℕ → Matrix κ ι ℂ} {M}
    (hm : Tendsto m gridFilter (𝓝 M))
    {x : Pairs (Deck ι)} {v} (hx : Delta x v) :
    HasLift (both (fun n => ComplexDigits.round (m n)) x) (M *ᵥ v) := by
  let r (z : ∀ n, Deck ι n) n := chop (m n *ᵥ ComplexDigits.value (z n))
  refine ⟨fun n => r x.1 n - r x.2 n, ?_, .of_forall fun n => ?_⟩
  · have err (z : ∀ n, Deck ι n) :
        Tendsto (fun n => m n *ᵥ loc n (z n) - phys n (r z n)) gridFilter (𝓝 0) := by
      simp only [loc_value, mulVec_smul]
      exact chop_limit _
    have h₀ : Tendsto (fun n => m n *ᵥ (loc n (x.1 n) - loc n (x.2 n))) gridFilter (𝓝 (M *ᵥ v)) :=
      ((continuous_fst.matrix_mulVec continuous_snd).tendsto (M,v)).comp
        (hm.prodMk_nhds (delta_iff.mp hx))
    have h := h₀.sub ((err x.1).sub (err x.2))
    simp only [sub_self, sub_zero, mulVec_sub] at h
    refine h.congr (fun n => ?_)
    rw [map_sub]
    rw [sub_sub_sub_comm (m n *ᵥ loc n (x.1 n)) (m n *ᵥ loc n (x.2 n)),
      sub_sub_cancel, sub_sub_cancel]
  · rw [map_sub]
    dsimp only [r]
    rw [post_chop, post_chop]
    rfl

variable [Finite κ]

private lemma aft (p : GridEquiv (ι ⊕ κ) (ι ⊕ κ)) :
    ∀ᶠ x in germ (Deck (ι ⊕ κ)),
      let z := both (fun n a => (dyad ι κ n (p n a)).2) x
      ∀ w, HasLift z w → Delta z w :=
  germ_pull _ (fun _ =>
    .comp .snd (.comp (.equivalence _) (.equivalence _))) delta_lift

lemma realizes_slant {m : ℕ → Matrix κ ι ℂ} {M}
    (hm : Tendsto m gridFilter (𝓝 M)) :
    GridRealization (slant M) (fun n => upGate n (m n)ᵀ) where
  warp := by
    filter_upwards [aft (fun n => upGate n (m n)ᵀ)] with x h v hx
    obtain ⟨hl, hr⟩ := delta_sum_iff.mp hx
    exact delta_sum_iff.mpr ⟨hl, h _ (hr.drifts.sub (drift_round hm hl))⟩
  back := by
    filter_upwards [aft (fun n => (upGate n (m n)ᵀ).symm)] with x h v hx
    obtain ⟨hl, hr⟩ := delta_sum_iff.mp hx
    exact delta_sum_iff.mpr ⟨hl, h _ (hr.drifts.add (drift_round hm hl))⟩

lemma cut_slant (M : Matrix κ ι ℂ) : Realizable (slant M) :=
  (realizes_slant tendsto_const_nhds).cut

variable [Facts] [Ready] {d : Microstates}

lemma continuous_act_slant_fixed (x : d.Pad (ι ⊕ κ)) :
    Continuous (fun M => act (slant M) x) := by
  have : SequentialSpace (Matrix κ ι ℂ) := inferInstanceAs (SequentialSpace (κ → ι → ℂ))
  rw [continuous_iff_seqContinuous]
  intro m M hm
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra h
  obtain ⟨k, hk, far⟩ := subseq_forall_of_frequently
    (p := fun L => ¬ dist (act (slant L) x) (act (slant M) x) < ε) hm (not_eventually.mp h)
  let r (L : Matrix κ ι ℂ) n := run (upGate n Lᵀ) (x.rep n)
  have hr L : Realizes (r L) (act (slant L) x) :=
    (realizes_slant tendsto_const_nhds).realizes x.realizes
  obtain ⟨t, ht, _, ht'⟩ := slow (fun n i => ε / 2 < dist (r (m (k i)) n) (r M n)) fun i =>
    ((hr _).dist (hr _)).eventually
      (lt_mem_nhds ((half_lt_self hε).trans_le (not_lt.mp (far i))))
  have small := (realizes_slant (hk.comp ht)).agree (realizes_slant tendsto_const_nhds) x.fine
  obtain ⟨_, h₁, h₂⟩ := (ht'.and (small.eventually (gt_mem_nhds (half_pos hε)))).exists
  exact (lt_asymm h₁ h₂)

variable {T : Type*} {l : Filter T}

lemma tendsto_act_slant {m : T → Matrix κ ι ℂ} {M}
    {x : T → d.Pad (ι ⊕ κ)} {z} (hm : Tendsto m l (𝓝 M)) (hx : Tendsto x l (𝓝 z)) :
    Tendsto (fun t => act (slant (m t)) (x t)) l (𝓝 (act (slant M) z)) := by
  have h : Tendsto (fun t => act (slant (m t)) z) l (𝓝 (act (slant M) z)) :=
    ((continuous_act_slant_fixed z).tendsto M).comp hm
  refine h.congr_dist ?_
  simp only [(isometry_act (cut_slant _)).dist_eq]
  simpa using (tendsto_const_nhds (x := z)).dist hx

end Slant

/-! ## Balancing -/

variable [Fintype ι] [Fintype κ]

def tilt (M : Matrix κ ι ℂ) : Chart (ι ⊕ κ) (κ ⊕ ι) :=
  (slant M).trans (reindexChart (Equiv.sumComm ..))

omit [Fintype κ] in
lemma tilt_apply (M : Matrix κ ι ℂ) (v) :
    tilt M v = Sum.elim (v ∘ Sum.inr - M *ᵥ (v ∘ Sum.inl)) (v ∘ Sum.inl) := by
  funext i
  cases i <;> rfl

lemma cut_tilt (M : Matrix κ ι ℂ) : Realizable (tilt M) :=
  (cut_slant _).trans (cut_reindexChart _)

def balance (M : Matrix κ ι ℂ) (N : Matrix ι κ ℂ) : Chart (ι ⊕ κ) (κ ⊕ ι) :=
  ((tilt (-M)).trans (tilt N)).trans (tilt (-M))

lemma cut_balance (M : Matrix κ ι ℂ) (N : Matrix ι κ ℂ) : Realizable (balance M N) :=
  ((cut_tilt _).trans (cut_tilt _)).trans (cut_tilt _)

section
variable [Facts] [Ready] {d : Microstates} {T : Type*} {l : Filter T}
  {m : T → Matrix κ ι ℂ} {M : Matrix κ ι ℂ}
  {x : T → d.Pad (ι ⊕ κ)} {z : d.Pad (ι ⊕ κ)}

lemma tendsto_act_tilt (hm : Tendsto m l (𝓝 M)) (hx : Tendsto x l (𝓝 z)) :
    Tendsto (fun t => act (tilt (m t)) (x t)) l (𝓝 (act (tilt M) z)) := by
  simp only [tilt, act_trans (cut_slant _) (cut_reindexChart _), act_reindexChart]
  exact ((d.continuous_reindex _).tendsto _).comp (tendsto_act_slant hm hx)

lemma tendsto_act_balance {n : T → Matrix ι κ ℂ} {N}
    (hm : Tendsto m l (𝓝 M)) (hn : Tendsto n l (𝓝 N)) (hx : Tendsto x l (𝓝 z)) :
    Tendsto (fun t => act (balance (m t) (n t)) (x t)) l (𝓝 (act (balance M N) z)) := by
  simp only [balance, act_trans ((cut_tilt _).trans (cut_tilt _)) (cut_tilt _),
    act_trans (cut_tilt _) (cut_tilt _)]
  exact tendsto_act_tilt hm.neg (tendsto_act_tilt hn (tendsto_act_tilt hm.neg hx))

end

variable [DecidableEq ι] [DecidableEq κ]
  {M : Matrix κ ι ℂ} {N : Matrix ι κ ℂ}

/-- Coordinate chart from a label matrix. -/
def label (h : InversePair M N) : Chart ι κ :=
  h.linearEquiv.toEquiv

lemma label_apply (h : InversePair M N) (v) : label h v = M *ᵥ v := rfl

lemma label_symm_apply (h : InversePair M N) (v) : (label h).symm v = N *ᵥ v := rfl

lemma balance_eq (h : InversePair M N) :
    balance M N = side (label h) (label h.symm.neg) := by
  refine Equiv.ext fun v => ?_
  simp only [balance, Equiv.trans_apply, tilt_apply, Sum.elim_comp_inl,
    Sum.elim_comp_inr, side_apply, label_apply, neg_mulVec, sub_neg_eq_add]
  rw [mulVec_add, mulVec_mulVec, h.left, one_mulVec, sub_add_cancel_right,
    mulVec_neg, mulVec_mulVec, h.right, one_mulVec, ← sub_eq_add_neg, add_sub_cancel_left]

lemma stable_label (h : InversePair M N) : StablyRealizable (label h) := by
  have c := cut_balance M N
  rw [balance_eq h] at c
  exact stable_of c

variable [Facts] [Ready] {d : Microstates}

lemma balance_label (h : InversePair M N) (x : d.Pad ι) (y : d.Pad κ) :
    (d.splitGrade (act (balance M N) (d.tensor x y))).1 = stableAct (label h) x := by
  have c := cut_balance M N
  rw [balance_eq h] at c ⊢
  exact stableAct_first c x y

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
