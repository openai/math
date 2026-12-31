module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesInvoice
public import OAI.NumberTheory.Langlands.LatticeModifications.JetRay

/-!
# Invoice coverage via sharp rays

Aperture coverage from detecting deeper-priced radial rectangles.
We need tests at a single ceiling: lesser heights follow by scalar lowering.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


section nil

variable {α : Type*} [Lattice α] [Ranked α] [Lowers α]

lemma le_by_lower {x y : α} {t T : ℝ} (ht : 0 < t) (h : x ≤ y ⊔ lower t x)
    (hT : lower T x ≤ y) : x ≤ y := by
  have e (n : ℕ) : x ≤ y ⊔ lower (n*t) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm (_*_), lower_add ht.le (by positivity)]
      exact h.trans (sup_le le_sup_left
        ((lower_mono t ih).trans (by rw [lower_sup]; exact sup_le_sup (lower_le ..) le_rfl)))
  obtain ⟨n, hn⟩ := exists_nat_gt (T/t)
  exact (e n).trans (sup_le le_rfl ((lower_anti ((div_lt_iff₀ ht).mp hn).le _).trans hT))

omit [Lowers α] in
lemma gap_sup_same (x y z : α) : gap (x ⊔ z) (y ⊔ z) ≤ gap x y := by
  rw [gap_eq, sup_assoc, sup_eq_right.mpr le_sup_right, ← gap_eq]
  exact gap_anti_right le_sup_left _

end nil

open Filter Snapshot
open scoped Topology

variable {C : Ac} [Abel C] [EMeasured C] {X Y : C} {a : Shutter X} {b : Shutter Y}

lemma Shaft.gap_win {H t : ℝ} (S : Shaft a) (hH : 0 ≤ H) (ht : 0 ≤ t) :
    gap (S.win (H+t)) (S.win H) = t * S.rate := by
  rw [gap_eq, sup_eq_left.mpr (S.mono (le_add_of_nonneg_right ht)),
    S.length (add_nonneg hH ht), S.length hH, add_mul, add_sub_cancel_left]

lemma Snapshot.push_mono (b : Shutter Y) (f : Mor X Y) :
    Monotone (push b f : Snapshot a → Snapshot b) :=
  fun _ _ h => val_le.mp (f.push_mono (val_le.mpr h))

lemma Snapshot.push_sup (b : Shutter Y) (f : Mor X Y) (x y : Snapshot a) :
    push b f (x ⊔ y) = push b f x ⊔ push b f y :=
  Snapshot.ext (f.push_sup ..)

/-- Rectangles recover high shelf after slope-q lag. -/
structure Lag (b : Shutter Y) (f : Mor X Y) (D : ℝ → Beam (Snapshot a))
    (M H : ℝ) (high dust : Snapshot b) (q : ℝ) : Prop where
  intertwine (x : Snapshot a) (t) : push b f (lower t x) = lower t (push b f x)
  H_pos : 0 < H
  M_nonneg : 0 ≤ M
  q_nonneg : 0 ≤ q
  expose : ∃ᶠ t in 𝓝[>] (0 : ℝ), push b f (D t (H+M)) ≤ high
  detect : ∃ᶠ t in 𝓝[>] (0 : ℝ), high ≤ push b f (D t (H+M+t*q)) ⊔ dust

namespace Lag

variable [ELengthComplete C] {f : Mor X Y} {D : ℝ → Beam (Snapshot a)}
    {rate : ℝ → ℝ} (law : RadialLaw D rate)
    {M H q : ℝ} {high dust : Snapshot b} (L : Lag b f D M H high dust q)

private lemma tiny (p r : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t * p * r ≤ ε :=
  (show Continuous (fun t : ℝ => t * p * r) by fun_prop).continuousWithinAt.eventually
    (ge_mem_nhds (by simpa using he))

private lemma pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin

include L

lemma loads {p} (hp : 0 ≤ p) : push b f ((law.jet p).win (H+M)) ≤ high := by
  have e := add_pos_of_pos_of_nonneg L.H_pos L.M_nonneg
  apply le_by_gap
  intro ε he
  obtain ⟨t, hx, ht, hb, hg⟩ :=
    (L.expose.and_eventually
      (pos.and
        ((tiny p 1 e).and (tiny p (law.jet p).rate he)))).exists
  rw [mul_one] at hb
  refine ⟨push b f ((law.jet p).win (H+M-t*p)), ?_, ?_⟩
  · have hz := law.above ht hp (sub_nonneg.mpr hb)
    rw [add_sub_cancel] at hz
    exact (push_mono b f hz).trans hx
  refine (gap_push_le ..).trans ?_
  simpa only [sub_add_cancel] using
    ((law.jet p).gap_win (sub_nonneg.mpr hb) (mul_nonneg ht.le hp)).le.trans hg

lemma recover_lt {p} (hp : q < p) :
    high ≤ push b f ((law.jet p).win (H+M)) ⊔ lower H high ⊔ dust := by
  have e := add_pos_of_pos_of_nonneg L.H_pos L.M_nonneg
  rw [sup_assoc]
  refine gap_nonpos.mp (le_of_forall_pos_le_add fun ε he => ?_)
  rw [zero_add]
  obtain ⟨t, hx, ht, hb, hg⟩ :=
    (L.detect.and_eventually (pos.and ((tiny (p-q) 1 e).and
      (tiny q (law.jet p).rate he)))).exists
  rw [mul_one] at hb
  have lagpos := mul_pos ht (sub_pos.mpr hp)
  have tq := mul_nonneg ht.le L.q_nonneg
  let V := push b f ((law.jet p).win (H+M+t*q))
  have hrec : high ≤ V ⊔ (lower H high ⊔ dust) := by
    apply le_by_lower (T := H) lagpos _ (le_sup_left.trans le_sup_right)
    have ar : t*p + (H+M - t*(p-q)) = H+M+t*q := by ring
    let r := (H+M+t*q)/t
    have hr := law.replace ht (L.q_nonneg.trans hp.le) (sub_nonneg.mpr hb)
      (b := r) (by rw [ar]; dsimp [r]; rw [mul_div_cancel₀ _ ht.ne'])
    rw [ar] at hr
    have hr' := push_mono b f hr
    rw [push_sup] at hr'
    refine hx.trans (sup_le (hr'.trans (sup_le (le_sup_left.trans le_sup_left) ?_))
      (le_sup_right.trans (le_sup_right.trans le_sup_left)))
    rw [← (law.jet r).lowers lagpos.le (sub_nonneg.mpr hb), sub_add_cancel, L.intertwine]
    have hr0 : 0 ≤ r := div_nonneg (add_nonneg e.le tq) ht.le
    exact (lower_mono _ (L.loads law hr0)).trans le_sup_right
  refine (gap_mono_left hrec _).trans ((gap_sup_same ..).trans ((gap_push_le ..).trans ?_))
  rw [Shaft.gap_win _ e.le tq]
  exact hg

lemma recover {p} (hp : q ≤ p) (hc : ContinuousWithinAt rate (Set.Ioi p) p) :
    high ≤ push b f ((law.jet p).win (H+M)) ⊔ lower H high ⊔ dust := by
  rw [sup_assoc]
  refine gap_nonpos.mp (le_of_forall_pos_le_add fun ε he => ?_)
  rw [zero_add]
  have ct : Tendsto (fun j => (H+M) * rate j - (H+M) * rate p)
      (𝓝[>] p) (𝓝 ((H+M) * rate p - (H+M) * rate p)) :=
    (tendsto_const_nhds.mul hc).sub tendsto_const_nhds
  obtain ⟨j, hj, hg⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ j in 𝓝[>] p, p < j)
    (ct.eventually (ge_mem_nhds (a := ε) (by simpa using he)))).exists
  have rec' := L.recover_lt law (hp.trans_lt hj)
  rw [sup_assoc] at rec'
  refine (gap_mono_left rec' _).trans ((gap_sup_same ..).trans ((gap_push_le ..).trans ?_))
  have e := add_nonneg L.H_pos.le L.M_nonneg
  rw [gap_eq, sup_eq_left.mpr (law.win_mono hj.le le_rfl), Shaft.length _ e, Shaft.length _ e,
    law.rate_jet, law.rate_jet]
  exact hg

lemma load_cash {p} (hp : 0 ≤ p) :
    push b f ((law.jet p).win M) ≤ lower H high := by
  rw [← (law.jet p).lowers L.H_pos.le L.M_nonneg, L.intertwine, add_comm M]
  exact lower_mono _ (L.loads law hp)

end Lag

end OAI.NumberTheory.Langlands.LatticeModifications
