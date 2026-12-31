module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Track

/-!
# Transmission by two-strip propagation

Given bottom/top/end estimates and affine propagation from collars,
bound an excess shift on the shallow checkpoint. This excess can
always be contracted by the ratio of the checkpoint depths. Use an
arbitrarily small excess in a final high propagation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

variable {G : Type*} [Fintype G]
variable {X : Type*} [Lattice X] [Ranked X] [BT X]
         {Y : Type*} [Lattice Y] [Ranked Y] [BT Y]
         {Z : Type*} [Lattice Z] [Ranked Z] [BT Z]

variable {o : X} {p : Y} {P : BT.Product X Y Z}
    [MetricSpace Y] [BTMetric Y] [BT.Flat Y]
    {L A : ℝ} {r : G → ℝ → X} {m : G → ℝ → Y}
    {b : G → ℝ → ℝ} {z : Z}
    {τ W lo hi : ℝ}

omit [MetricSpace Y] [BTMetric Y] in
lemma Sample.Good.light_le {s : Sample G X Y} (h : s.Good o)
    (hL : 0 < L) (hb : Funds L A b) (hz : P.mul o p ≤ z) :
    s.light P p L b ≤ shift z (s.span * A) := by
  refine (P.mul_mono h.below
    (pulse_le_base _ _ (mul_pos hL h.pos) (hb.receipt_speed h.nonneg) _
      (hb.receipt_le h.nonneg))).trans ?_
  rw [P.mul_shift]
  exact shift_mono hz le_rfl

lemma Funds.receipt_le_one (hb : Funds L A b) {δ : G → ℝ} (h : 0 ≤ δ) (j : G) (x : ℝ) :
    receipt b δ x ≤ δ j * b j x + ((∑ i, δ i) - δ j) * A := by
  classical
  rw [receipt, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ δ (Finset.mem_univ j), add_sub_cancel_left,Finset.sum_mul]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hb.le i x) (h i))

lemma Sample.Top.light_le {s : Sample G X Y} (h : Top r m L τ s)
    (hL : 0 < L) (hA : 0 ≤ A)
    (hb : Funds L A b) (hm : ∀ j, Earlier p (m j))
    {H : ℝ} (hz : Screens P o p r m L b H z) (hs : s.span ≤ H) :
    s.light P p L b ≤ shift z (τ*A) := by
  obtain ⟨j,hj,hτ,hx,hy⟩ := h.marker
  have hle : s.depths j ≤ s.span :=
    Finset.single_le_sum (fun i _ => h.nonneg i) (Finset.mem_univ j)
  have ht := mul_pos hL hj
  have ht' := mul_le_mul_of_nonneg_left hle hL.le
  have hv := hb.speed_one j hj.le
  have he := pulse_le_shift p s.y (ht.trans_le ht') (hb.receipt_speed h.nonneg) (hv.mono ht')
    (τ*A) (fun x => (hb.receipt_le_one h.nonneg j x).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hτ hA)))
  refine (P.mul_mono hx he).trans ?_
  rw [P.mul_shift,hy, ← pulse_interp _ _ ht ht' hv, hm j ht ht']
  exact shift_mono (hz.2 j _ hj (hle.trans hs)) le_rfl

variable {δ : G → ℝ} {i : G}

lemma le_light {x : X}
    (hb : Funds L A b) (hm : Earlier p (m i))
    (hL : 0 < L) (hδ : 0 ≤ δ) (hδ' : 0 < ∑ j, δ j)
    (s : Sample G X Y) (hs : δ ≤ s.depths)
    (hx : x ≤ s.x) (hy : s.y = m i (L*s.span)) :
    let t := L * (∑ j, δ j)
    P.mul x (pulse p (m i t) t (receipt b δ)) ≤ s.light P p L b := by
  have ht := mul_pos hL hδ'
  have ht' : L * (∑ j, δ j) ≤ L*s.span :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hs j) hL.le
  dsimp only
  rw [Sample.light,hy, ← hm ht ht',pulse_interp _ _ ht ht' (hb.receipt_speed hδ)]
  exact P.mul_mono hx (pulse_le_pulse _ _ (ht.trans_le ht')
    ((hb.receipt_speed hδ).mono ht') (hb.receipt_speed (hδ.trans hs)) (hb.receipt_mono hs))

private lemma contract {α : ℝ} (hα : 0 ≤ α) (hα' : α < 1) (good : ℝ → Prop)
    {e : ℝ} (he : 0 ≤ e) (h : good e)
    (hc : ∀ x, 0 ≤ x → good x → good (α*x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, 0 ≤ x ∧ x ≤ ε ∧ good x := by
  have g (n : ℕ) : good (α^n*e) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact hc _ (by positivity) ih
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hα hα').mul_const e
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (ge_mem_nhds hε)).exists
  exact ⟨_,by positivity,hn,g n⟩

lemma shield_of_track
    {probes : Set X}
    (hL : 0 < L) (hA : 0 ≤ A) (hm : ∀ j, Earlier p (m j))
    (hδ : 0 ≤ δ) (hδ' : 0 < ∑ j, δ j) (hτ : 0 ≤ τ) (hW : 0 ≤ W)
    (tracks : ∀ lo hi : ℝ, 0 < lo → 0 < hi →
      Track P o p r m L A i δ probes τ W lo hi) :
    Shield P o p r m L A i δ probes := by
  intro b hb ε hε
  let c := ε / (2 + W)
  have hc : 0 < c := by unfold c; positivity
  have hce : c + c + c*W = ε := by
    linarith only [show c * (2+W) = ε from div_mul_cancel₀ ε (by positivity)]
  let lo := c / (A+1)
  let hi := (τ*A + 1) / c
  have hlo : 0 < lo := by unfold lo; positivity
  have hhi : 0 < hi := by unfold hi; positivity
  have hbott : lo*A ≤ c := by
    linarith only [show lo * (A+1) = c from div_mul_cancel₀ c (by positivity),hlo]
  have htop : τ*A ≤ c*hi := by
    linarith only [show hi*c = τ*A+1 from div_mul_cancel₀ _ hc.ne']
  obtain ⟨H,U,V,exit,u,v,hH,hu,hu',hU,hV,low,high,hx⟩ := tracks lo hi hlo hhi
  have hv := hu.trans hu'
  refine ⟨H,hH,?_⟩
  intro z hz
  let good (e : ℝ) := ∀ s ∈ U,
    Sample.light P p L b s ≤ shift z (c+e+c*s.span)
  have base : good (u*A) := by
    intro s hs
    obtain ⟨hg,hs'⟩ := hU s hs
    refine (hg.light_le hL hb hz.1).trans (shift_mono le_rfl ?_)
    exact (mul_le_mul_of_nonneg_right hs' hA).trans
      ((le_add_of_nonneg_left hc.le).trans (le_add_of_nonneg_right
        (mul_nonneg hc.le hg.pos.le)))
  have propagate (e) (he : 0 ≤ e) (ge : good e) (s) (hs : s ∈ V ∪ exit) :
      Sample.light P p L b s ≤ shift z (c+e+c*s.span) := by
    refine high hb z _ _ ?_ s hs
    rintro t (ht | ⟨htop',hhi',ht⟩)
    · exact ge t ht
    · refine (htop'.light_le hL hA hb hm hz ht).trans (shift_mono le_rfl ?_)
      exact htop.trans ((mul_le_mul_of_nonneg_left hhi' hc.le).trans
        (le_add_of_nonneg_left (add_nonneg hc.le he)))
  have smaller (e) (he : 0 ≤ e) (ge : good e) : good (u/v*e) := by
    intro s hs
    refine (low hb z c (c+e/v) ?_ s hs).trans (shift_mono le_rfl ?_)
    · rintro t (⟨hg,ht⟩|ht)
      · exact (hg.light_le hL hb hz.1).trans (shift_mono le_rfl
          ((mul_le_mul_of_nonneg_right ht hA).trans
            (hbott.trans (le_add_of_nonneg_right
              (mul_nonneg (add_nonneg hc.le (div_nonneg he hv.le)) hg.pos.le)))))
      · refine (propagate e he ge t (Or.inl ht)).trans (shift_mono le_rfl ?_)
        linarith only [div_mul_cancel₀ e hv.ne',
          mul_le_mul_of_nonneg_left (hV t ht) (div_nonneg he hv.le)]
    · linarith only [mul_le_mul_of_nonneg_left (hU s hs).2 (div_nonneg he hv.le),
        show e/v*u = u/v*e by ring]
  obtain ⟨e,he,he',ge⟩ := contract (div_nonneg hu.le hv.le) ((div_lt_one hv).mpr hu')
    good (mul_nonneg hu.le hA) base smaller hc
  intro x hx'
  obtain ⟨s,hs,hd,hw,hx,hy⟩ := hx x hx'
  refine (le_light hb (hm i) hL hδ hδ' s hd hx hy).trans
    ((propagate e he ge s (Or.inr hs)).trans (shift_mono le_rfl ?_))
  exact (add_le_add (add_le_add le_rfl he') (mul_le_mul_of_nonneg_left hw hc.le)).trans_eq hce

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
