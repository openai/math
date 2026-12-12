module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ProductDilution
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.QuotientShift

/-!
# Preparing a residue by annealing

Two chords to grade. First go a short way toward the quotient reading,
then undo the heating by going the same fraction toward the opposite
template on the quotient coordinate. *Arithmetic estimates* §K2prep; cooling both
factors at once, before removing any ancillas.
-/

public section

/-!
# Tray dilution calculation

See Tray credits.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Tray

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

variable {W : Type*} [GateSystem W] {S : W → Type*} [Wires S] {X Y : W}
  [∀ X, MetricSpace (S X)] [Nice S]

theorem sq_column (a b : S X) (n : ℕ) :
    dist (column a n) (column b n) ^ 2 = (n+1:ℝ) * dist a b ^ 2 := by
  induction n with
  | zero => simp [column]
  | succ n ih =>
    rw [column, column, sq_pack, ih, Nat.cast_succ]
    ring

variable [∀ X, Space (S X)]

theorem chord_column (a b : S X) (t : I) (n : ℕ) :
    chord (column a n) (column b n) t = column (chord a b t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [column, column, chord_pack, ih]
    exact (column.eq_2 ..).symm

variable [IsometricGates S]

theorem insert_rule : InsertRule S := by
  intro _ _ _ a b c t
  rw [← run_chord, chord_pack, chord_same]

omit [Nice S] in
theorem dist_mean (c : S Y) (p q : S (X ◇ Y)) (n : ℕ) :
    dist (mean c p n) (mean c q n) ≤ dist p q := by
  induction n with
  | zero => rw [mean, mean]
  | succ n ih =>
    rw [mean, mean]
    refine (dist_chord_le ..).trans ?_
    rw [dist_run, dist_run, dist_pack_right, dist_pack_right]
    nlinarith only [mul_le_mul_of_nonneg_left ih
      (sub_nonneg.mpr (part (n+1)).property.2)]

omit [IsometricGates S] in
theorem mean_pack (x : S X) (y c : S Y) (n : ℕ) :
    mean c (x ⊠ y) n = x ⊠ column (chord c y (part n)) n := by
  induction n with
  | zero =>
    rw [mean, column, show part 0 = 1 by ext; simp [part], chord_one]
  | succ n ih =>
    have fr : chord (chord c y (part n)) c (part (n+1)) = chord c y (part (n+1)) := by
      have h := chord_convexComb c y (part n) 0 (part (n+1))
      rw [chord_zero] at h
      rw [← h]
      congr 1
      ext
      simp [Set.Icc.coe_convexComb, part]
      field_simp
      ring
    rw [mean, ih, insertG, run_seq, run_assoc, run_par, run_swap, run_id, run_assoc,
      chord_pack, chord_pack, chord_same, chord_column, fr]
    rw [column.eq_2]

theorem dilutes (x : S X) (y c : S Y) (n : ℕ) : Dilutes x y c n := by
  have h : dist (mean c (x ⊠ y) n) (x ⊠ column c n) = dist y c / √(n+1:ℝ) := by
    rw [mean_pack, dist_pack_left]
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [sq_column, dist_chord_left, div_pow, Real.sq_sqrt (by positivity), dist_comm y]
    dsimp [part]
    field_simp
  exact ⟨mean_pack .., h, fun p =>
    (dist_triangle ..).trans (add_le_add (dist_mean c p _ n) h.le)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.Tray

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open Arena OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped unitInterval NNReal

section

private theorem snap {X : Type*} [MetricSpace X] [Space X] (f : ℝ≥0 → X) (r : ℝ)
    (hd : ∀ a b, dist (f a) (f b) = dist a b * r)
    (t : I) (h a : ℝ≥0) (ht : (t:ℝ)*a = h) :
    chord (f 0) (f a) t = f h := by
  have ha : (h:ℝ) ≤ a := ht ▸ mul_le_of_le_one_left a.2 t.property.2
  symm
  apply eq_chord
  · rw [hd,hd,NNReal.dist_eq, NNReal.dist_eq,NNReal.coe_zero,sub_zero,zero_sub,abs_neg,
      abs_of_nonneg (NNReal.coe_nonneg h), abs_of_nonneg (NNReal.coe_nonneg a), ← ht, mul_assoc]
  · rw [hd,hd,NNReal.dist_eq, NNReal.dist_eq,NNReal.coe_zero,zero_sub,abs_neg,
      abs_of_nonneg (NNReal.coe_nonneg a), abs_of_nonpos (sub_nonpos.mpr ha), ← ht]
    exact le_of_eq (by ring)

end

variable [Digit] [Arena.Facts] {A : Arena}
    {Q K : Type} [Alphabet Q] [Alphabet K]

private theorem warm {t : I} {a h : ℝ≥0} (th : (t:ℝ)*a = h) (x : A (Q × K)) :
    dist (chord x (A.anchor Q a ⊠ A.anchor K 0) t) (raise h x) ≤
      (t:ℝ) * dist x (A.anchor _ 0) := by
  let R := A.readRay (Prod.fst : Q × K → Q)
  have s := snap (fun u => R.flow u x) R.speed (fun u v => R.dist_flow_time u v x) t h a th
  rw [R.flow_zero] at s
  change chord x (raise a x) t = raise h x at s
  have anc : raise a (A.anchor (Q × K) 0) = A.anchor Q a ⊠ A.anchor K 0 := by
    rw [A.anchor_prod, raise_pack, A.shift_anchor, zero_add]
  rw [← s, ← anc]
  have e := R.dist_flow_le a (A.anchor (Q × K) 0) x
  rw [dist_comm (A.anchor _ _)] at e
  exact (dist_chord_tip ..).trans (mul_le_mul_of_nonneg_left e t.property.1)

namespace Glow

variable (G : Glow A) {X : Type} [Alphabet X]

section
variable {Y R : Type} [Alphabet Y] [Alphabet R]

omit [Digit] [Facts] in
private theorem squash {Z : Type*} [MetricSpace Z] [Space Z] (v w b : Z) (s : I) :
    dist (chord v b s) (chord w b s) ≤ dist v w := by
  refine (dist_chord_le ..).trans ?_
  rw [dist_self, mul_zero, add_zero]
  exact mul_le_of_le_one_left dist_nonneg (sub_le_self _ s.property.1)

omit [Alphabet X] [Facts] in
lemma dist_anneal (e : X ≃ Q × K) (t : I) (a h J : ℝ) (p q : G X) :
    dist (G.anneal e t a h J p) (G.anneal e t a h J q) ≤ dist p q :=
  (squash ..).trans ((squash ..).trans_eq (dist_run ..))

omit [Alphabet K] [Facts] in
lemma dist_post (d : K ≃ Y × R) (t : I) (a h J : ℝ) (p q : G (Q × K)) :
    dist (G.post d t a h J p) (G.post d t a h J q) ≤ dist p q := by
  unfold post
  dsimp only
  rw [dist_run]
  exact (squash ..).trans ((squash ..).trans_eq (dist_run ..))

omit [Alphabet X] [Facts] in
lemma dist_process (e : X ≃ Q × K) (d : K ≃ Y × R) (t : I) (a h J : ℝ)
    (m : ℕ) (p q : G X) :
    dist (G.process e d t a h J m p) (G.process e d t a h J m q) ≤ dist p q :=
  (Tray.dist_mean ..).trans ((G.dist_post ..).trans (G.dist_anneal ..))

omit [Alphabet K] in
private theorem post_dist (d : K ≃ Y × R) (t : I) (a h J : ℝ)
    (q : G Q) (k : G K) (y : G Y) (r : G R) (hJ : 0 ≤ J) :
    ∃ v,
      dist v (G.tile (Q × R) J) ≤ dist q (G.tile Q J) + dist r (G.tile R J) ∧
      dist (G.post d t a h J (q ⊠ k)) (y ⊠ v) =
        dist (G.anneal d t a h J k) (y ⊠ r) := by
  let q' := chord (chord q (G.tile Q J) t) (G.tile Q J) t
  refine ⟨q' ⊠ r, ?_, ?_⟩
  · rw [G.tile_prod Q R hJ]
    refine (dist_triangle _ (G.tile Q J ⊠ r) _).trans ?_
    rw [dist_pack_right, dist_pack_left]
    apply add_le_add_left
    unfold q'
    rw [dist_chord_right, dist_chord_right]
    exact (mul_le_of_le_one_left
      (mul_nonneg (sub_nonneg.mpr t.property.2) dist_nonneg) (sub_le_self _ t.property.1)).trans
      (mul_le_of_le_one_left dist_nonneg (sub_le_self _ t.property.1))
  · have eq : run (turn ..) (q' ⊠ (y ⊠ r)) = y ⊠ (q' ⊠ r) := by
      unfold turn
      dsimp only
      rw [run_seq, run_inv_assoc, run_seq, run_par, run_swap, run_id, run_assoc]
    unfold post
    dsimp only
    rw [run_par, run_id, chord_pack q (G.tile Q J), chord_pack (chord q _ _) (G.tile Q J), ← eq, dist_run]
    exact dist_pack_left _ _ _

end

variable [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {t : I} {a h : ℝ≥0} {J : ℝ} (th : (t:ℝ)*a = h) (aj : a ≤ J)
    {e : X ≃ Q × K} (he : GoodChart e)
    {x : A X} (hx : Caps 0 h x)

include th aj he hx in
private theorem heated :
    dist (chord (run e (G.record (A.shift x J))) (G.tile Q (a+J) ⊠ G.tile K J) t)
      (G.record (A.shift (gradeQ e x) (h+J) ⊠ A.shift (gradeK e x) J)) ≤
      ((t:ℝ)*dist x (A.anchor _ 0) + 6 * displacement id x x) + carryCost e (J+2*a) := by
  have ha : (h:ℝ) ≤ a := th ▸ mul_le_of_le_one_left a.2 t.property.2
  have j : 0 ≤ J := le_trans a.2 aj
  let r := run e.symm (A.anchor Q (a+J) ⊠ A.anchor K J)
  obtain ⟨hr,b⟩ := G.record_bilevel_spec e he.add j (le_add_of_nonneg_left (NNReal.coe_nonneg a))
  rw [show 2*((a:ℝ)+J)-J = J+2*a by ring] at hr
  have b' : run e (G.record r) = G.tile Q (a+J) ⊠ G.tile K J := by
    unfold r
    rw [b, bilevel, show e.symm = (invG e : Q × K ⇝ X) from rfl, run_inv']
  have h0 := NNReal.coe_nonneg h
  have cx : Caps 0 (J+2*a) (A.shift x J) := (hx.shift J).mono (by linarith) (by linarith)
  have cy : Caps 0 (J+2*a) (A.shift (gradeQ e x) (h+J) ⊠ A.shift (gradeK e x) J) :=
    Caps.pack (((hx.gradeQ he).shift _).mono (by linarith) (by linarith))
      (((hx.gradeK he).shift _).mono (by linarith) (by linarith))
  rw [← b', ← run_chord, ← G.record_chord cx hr]
  refine (G.run_estimate (cx.chord hr t) cy e).trans (add_le_add_left ?_ _)
  rw [run_chord, show e.symm = (invG e : Q × K ⇝ X) from rfl, run_inv', A.run_shift,
    ← A.shift_shift, ← A.shift_pack]
  have v := warm th (run e x)
  rw [← A.run_anchor e 0, dist_run] at v
  have d := (dist_triangle ..).trans (add_le_add v (separation he hx (sub_zero _).le))
  rw [← A.dist_shift_shift _ _ J, show A.shift _ J = _ from
    (A.isometry_shift J).map_chord _ _ t, A.shift_pack, A.shift_anchor, A.shift_anchor, zero_add] at d
  exact d

include th aj he hx in
theorem anneal_error :
    dist (G.anneal e t a h J (G.record (A.shift x J)))
      (G.record (A.shift (gradeQ e x) J) ⊠ G.record (A.shift (gradeK e x) J)) ≤
      2 * (t:ℝ) * dist x (A.anchor _ 0) + 6 * displacement id x x + carryCost e (J+2*a) := by
  let q := gradeQ e x
  let k := gradeK e x
  let m : ℝ := h+J-a
  let y u := A.shift q u ⊠ A.shift k J
  have ha : (h:ℝ) ≤ a := th ▸ mul_le_of_le_one_left a.2 t.property.2
  have h0 := NNReal.coe_nonneg h
  have ml : 0 ≤ m := by unfold m; linarith
  have mu : m ≤ J := by unfold m; linarith
  have qc (u) (l : 0 ≤ u) (z : u ≤ h+J) : Caps 0 (J+2*a) (A.shift q u) :=
    ((hx.gradeQ he).shift _).mono (by linarith) (by linarith)
  have kc : Caps 0 (J+2*a) (A.shift k J) := ((hx.gradeK he).shift _).mono (by linarith) (by linarith)
  have hm := (qc m ml (by linarith)).pack kc

  have finish :
      chord (G.record (y (h+J))) (G.record (y m)) t =
        G.record (A.shift q J) ⊠ G.record (A.shift k J) := by
    rw [← G.record_chord ((qc _ (by linarith) le_rfl).pack kc) hm,
      chord_pack, chord_same]
    have c := snap (fun u => A.shift q (h+J-u)) √(width Q) (fun s u => by
      rw [A.dist_shift_time, Real.dist_eq, NNReal.dist_eq,
        sub_sub_sub_cancel_left, abs_sub_comm]) t h a th
    rw [NNReal.coe_zero, sub_zero, add_sub_cancel_left] at c
    rw [c]
    exact G.record_pack (qc J (by linarith) (by linarith)) kc

  have last : dist (G.tile Q m ⊠ G.tile K J) (G.record (y m)) ≤ dist x (A.anchor _ 0) := by
    have b : Caps 0 (J+2*a) (A.anchor Q m) := A.caps_anchor ml (by linarith)
    have c : Caps 0 (J+2*a) (A.anchor K J) := A.caps_anchor (by linarith) (by linarith)
    rw [← G.record_anchor Q ml, ← G.record_anchor K (by linarith : 0 ≤ J),
      ← G.record_pack b c, dist_comm, G.dist_record hm (b.pack c)]
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [sq_pack]
    have z := dist_grade e x (A.anchor _ 0)
    rw [gradeQ_anchor, gradeK_anchor, ← A.dist_shift_shift (gradeQ ..) _ m,
      ← A.dist_shift_shift (gradeK ..) _ J, A.shift_anchor, A.shift_anchor, zero_add, zero_add] at z
    exact z

  rw [← finish]
  refine (dist_chord_le ..).trans ((add_le_add
    ((mul_le_of_le_one_left dist_nonneg (sub_le_self 1 t.property.1)).trans (G.heated th aj he hx))
    (mul_le_mul_of_nonneg_left last t.property.1)).trans ?_)
  exact le_of_eq (by ring)

private theorem depth_dist {J : ℝ} {T : ℝ} (hj : 0 ≤ J) (h : Caps 0 T x) :
    dist (G.record (A.shift x J)) (G.tile X J) = dist x (A.anchor _ 0) := by
  have m := h.shift J
  have := h.ordered
  rw [zero_add] at m
  rw [← G.record_anchor X hj, G.dist_record (m.mono hj le_rfl)
    (A.caps_anchor hj (by linarith)), ← A.dist_shift_shift x _ J, A.shift_anchor, zero_add]

include th aj he hx in
theorem process_error {Y R : Type} [Alphabet Y] [Alphabet R] [AddCommGroup Y] [AddCommGroup R]
    {d : K ≃ Y × R} (hd : GoodChart d) (m : ℕ) :
    dist (G.process e d t a h J m (G.record (A.shift x J)))
      (G.record (A.shift (gradeQ d (gradeK e x)) J) ⊠ G.tile (Tray.slots (Q × R) m) J)
       ≤ 4 * (t:ℝ) * dist x (A.anchor _ 0)
       + 12 * displacement id x x + carryCost e (J+2*a) + carryCost d (J+2*a)
       + 2 * dist x (A.anchor _ 0) / √(m+1:ℝ) := by
  have hk := hx.gradeK he
  have dk := dist_gradeK e x (A.anchor _ 0)
  rw [gradeK_anchor] at dk
  have dup : displacement id (gradeK e x) (gradeK e x) ≤ displacement id x x := by
    apply le_of_sq_le_sq _ (by unfold displacement; positivity)
    have tri : Triangular e e id id id := ⟨fun _ => 0, by simp⟩
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (displacement_grade he tri hx.lower hx)
  have hj := le_trans a.2 aj
  let q := G.record (A.shift (gradeQ e x) J)
  let k := G.record (A.shift (gradeK e x) J)
  let y := G.record (A.shift (gradeQ d (gradeK e x)) J)
  let r := G.record (A.shift (gradeK d (gradeK e x)) J)
  obtain ⟨v, hv, eq⟩ := G.post_dist d t a h J q k y r hj
  have dq : dist q (G.tile Q J) ≤ dist x (A.anchor X 0) := by
    unfold q
    rw [G.depth_dist hj (hx.gradeQ he), ← gradeQ_anchor A e 0]
    exact dist_gradeQ ..
  have dr : dist r (G.tile R J) ≤ dist x (A.anchor X 0) := by
    unfold r
    rw [G.depth_dist hj (hk.gradeK hd), ← gradeK_anchor A d 0]
    exact (dist_gradeK ..).trans dk

  rw [← Tray.column_tile _ G hj]
  refine ((Tray.dilutes y v (G.tile (Q × R) J) m).stable _).trans (add_le_add ?_ ?_)
  · refine (dist_triangle _ (G.post d t a h J (q ⊠ k)) _).trans ?_
    rw [eq]
    refine (add_le_add ((G.dist_post ..).trans (G.anneal_error th aj he hx))
      (G.anneal_error th aj hd hk)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left dk t.property.1, dup]
  · rw [two_mul]
    exact div_le_div_of_nonneg_right (hv.trans (add_le_add dq dr)) (Real.sqrt_nonneg _)

end Glow
end OAI.NumberTheory.Transcendence.PeriodBounds
