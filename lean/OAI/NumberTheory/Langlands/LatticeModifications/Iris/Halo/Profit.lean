module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Buffer

/-! # Partial-generation profit charged to a depth step -/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}

variable {Z M : Type} {g : Country Z M}
variable {R : Country.Ray Z} {Ω δ x v y l u s H}
variable (shine : g.Shines R Ω δ x v y l u s H)
include shine

theorem fair_h : Fair R.h := fair _ shine.h_range
theorem fair_q : Fair R.q := fair _ shine.q_range
theorem fair_bump (i) : Fair (R.bump i) := fair _ (shine.bump i)
theorem fair_bid (i) : Fair (R.bid i) := by
  obtain ⟨f,c,-,hf,hc,e⟩ := shine.bid i
  rw [e]
  exact fair_plus hf hc

theorem fair_screen {w} (hw : 0 ≤ w) (i : R.I) :
    Fair (R.h + R.screen i w) := fair_add (fair_h shine) (fair_badge hw _)

theorem wpos : 0 < R.w u := (mul_pos (by norm_num) shine.b_pos).trans_le shine.w_low

theorem excl {i j} (h : i ≠ j) (z) (h' : 0 < R.bump i z) : R.bump j z = 0 := by
  refine (shine.bump j z).1.eq_or_lt.resolve_right (fun hp => ?_) |>.symm
  have k := shine.slack i j h z h'
  rw [shine.tight j z hp] at k
  exact (lt_add_of_pos_right _ (wpos shine)).not_ge k

variable {X : Cord d} [Rich X]


private theorem merge (p : Tariff Z X) (hp : p.Good) (s : Finset R.I) :
    Fair (R.h + ∑ i ∈ s, R.bump i) ∧
    buy p (R.h + ∑ i ∈ s, R.bump i) =
      buy p R.h ⊓ s.inf fun i => buy p (R.h + R.bump i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fair_h shine
  | insert i s hi ih =>
    have e : R.h + ∑ j ∈ insert i s, R.bump j =
        (R.h + R.bump i) ⊔ (R.h + ∑ j ∈ s, R.bump j) := by
      rw [Finset.sum_insert hi]
      ext z
      simp only [Pi.add_apply, Pi.sup_apply, Finset.sum_apply]
      rcases (shine.bump i z).1.eq_or_lt with h|h
      · rw [←h,zero_add,sup_eq_right.mpr (add_le_add le_rfl
          (Finset.sum_nonneg fun j _ => (shine.bump j z).1))]
      · rw [Finset.sum_eq_zero fun j hj => excl shine (by rintro rfl; contradiction) z h,
          add_zero, sup_eq_left.mpr (add_le_add le_rfl h.le)]
    have f := fair_add (fair_h shine) (fair_bump shine i)
    rw [e,expensive hp f ih.1,Finset.inf_insert,ih.2,inf_left_comm]
    exact ⟨fair_max f ih.1,rfl⟩

variable {p : Tariff Z X}

theorem merge_all (hp : p.Good) :
    buy p R.all = buy p R.h ⊓ Finset.univ.inf fun i => buy p (R.h + R.bump i) :=
  (merge shine p hp _).2


theorem merge_step (hp : p.Good) :
    lag R.b (buy p R.h) ≤ buy p R.all := by
  rw [merge_all shine hp]
  refine le_inf (swallow ..) (Finset.le_inf fun i _ => ?_)
  rw [←dearer hp (fair_h shine) shine.b_pos.le]
  exact dear hp (fair_add (fair_h shine) (fair_bump shine i))
    (fair_plus (fair_h shine) shine.b_pos.le)
    (fun z => add_le_add le_rfl (shine.bump i z).2)

theorem accrues (hp : p.Root g x) :
    d.bill (R.b * (1-δ-H) * g.gross x) ≤ toll (buy p R.h) (buy p R.all) := by
  obtain ⟨c,d,hc,hd,h⟩ := shine.profit
  rw [step (by rw [merge_all shine hp.toGood]; exact inf_le_left),
    paid hp (fair_h shine) hc, Country.Ray.all, paid hp (merge shine p hp.toGood _).1 hd, ←map_sub]
  exact Bud.mono_bill h

omit shine in
theorem toll_PG {a b : Patch X} (h : b ≤ a) (c) :
    toll a b = toll a c - toll b c + toll (a ⊓ c) b := by
  rw [step h,toll_inf a c,toll_inf b c,toll_inf (a ⊓ c) b,show (a ⊓ c) ⊓ b = b ⊓ c by
    rw [inf_comm a,inf_assoc,inf_eq_right.mpr h,inf_comm]]
  abel


/-- One step in testing against loss at `c`. -/
theorem profit (hp : p.Root g x) {F : Cord d} [Rich F] (hf : Pure F)
    (c : Patch (X*F)) {z : ℝ} (hz : 0 ≤ z) :
    d.bill (R.b * (1-δ-H) * g.gross x) ≤
      toll (lag z (wall F (buy p R.h))) c -
      toll (lag (z+R.b) (wall F (buy p R.h))) c +
      toll (wall F (buy p R.h) ⊓ lift z c) (wall F (buy p R.all)) := by
  apply (accrues shine hp).trans
  rw [←hf.wall, toll_PG (wall_le _ (by rw [merge_all shine hp.toGood]; exact inf_le_left))
    (lift z c),add_comm z, lag_add shine.b_pos.le hz,
    cutback _ c, cutback _ c, ←wall_lag]
  exact add_le_add (sub_le_sub le_rfl
    (lower_toll (wall_le _ (merge_step shine hp.toGood)) _)) le_rfl

omit shine

/-- Sum depth-step inequality over all steps of length b with the
*starting* point strictly before T. -/
theorem staircase {T b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    (f : ℝ → Bud d.U)
    (nn : ∀ z, 0 ≤ z → 0 ≤ f z)
    (pay : ∀ z, 0 ≤ z → z < T → d.bill (b*r) ≤ f z - f (z+b)) :
    d.bill (T*r) ≤ f 0 := by
  have stop (z : ℝ) (hz : 0 ≤ z) (h : T ≤ z) : d.bill ((T-z)*r) ≤ f z := by
    exact (Bud.mono_bill (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hr)).trans
      ((map_zero _).trans_le (nn z hz))
  have go (n : ℕ) (z : ℝ) (hz : 0 ≤ z) (h : T ≤ z + n*b) :
      d.bill ((T-z)*r) ≤ f z := by
    induction n generalizing z with
    | zero => exact stop z hz (by simpa using h)
    | succ n ih =>
      rcases le_or_gt T z with k|k
      · exact stop z hz k
      rw [show (T-z)*r = b*r + (T-(z+b))*r by ring,map_add]
      rw [Nat.cast_succ] at h
      exact (add_le_add (pay z hz k) (ih _ (add_nonneg hz hb.le) (by linarith))).trans_eq
        (sub_add_cancel ..)
  obtain ⟨n,hn⟩ := exists_nat_gt (T/b)
  simpa only [sub_zero] using go n 0 le_rfl (by simpa using ((div_lt_iff₀ hb).mp hn).le)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
