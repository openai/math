module

public import OAI.NumberTheory.Langlands.Separation.PermSeed
import OAI.NumberTheory.Langlands.Separation.Smoothing
import OAI.NumberTheory.Langlands.ArrayWidth
import OAI.NumberTheory.Langlands.Score.NormalizedBounds

/-!
# Permutation seed from the primitive estimate

Work on two registers (the main array and a smaller one). Smoothing
gives a cheap motion and cheap Walsh tests on the smaller register,
and simultaneously plain constraints on the main one. Switching
the smaller is therefore cheap. Thus switching the main register
alone retains macroscopic displacement, and one can externalize
the smaller for the desired motion.
-/

namespace OAI.NumberTheory.Langlands.Separation

open Score Filter ArrayLens

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]
  {s d a : ℝ} {m N : ℕ} {E : C}

private theorem small_list {z m r A : ℕ} (hN : 0 < N) (ha : N ≤ A)
    (hz : z^A ≤ 2^m) :
    z + 1 ≤ 2 ^ (4*((r+m)/N + 1)) := by
  let b := (r+m)/N + 1
  have i : m < b * A := calc
    _ ≤ r + m := by omega
    _ < N * b := Nat.lt_mul_div_succ _ hN
    _ ≤ _ := by rw [Nat.mul_comm]; gcongr
  have j : z < 2^b := by
    by_contra! h
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) i).not_ge
      (by rw [pow_mul]; exact (Nat.pow_le_pow_left h _).trans hz)
  exact Nat.le_trans j (Nat.pow_le_pow_right (by decide) (by omega))

private theorem width_lower {I : Type} [Finite I] {F : Score (Sb (copies I E))}
    (hi : Nat.card I = 2^m)
    (hf : F.InRange (-1) 1) (hs : 0 < s) (hsw : s/2 ≤ F.switch)
    (hw : F.moved2 (Walsh.wave hi) ≤ 6*d) (hd : d ≤ s^2/1000) :
    ∃ x : I → ℝ, (∀ i, |x i| ≤ 1) ∧ s^2/48 ≤ F.width x := by
  obtain ⟨x, hx, w⟩ := Walsh.switch_width hi hf.l2.l1
  refine ⟨x, hx, ?_⟩
  linarith [hf.switch_sq, moved1_le_moved2 hf.l2 (Walsh.wave hi),
    sq_nonneg s, pow_le_pow_left₀ (by positivity) hsw 2]

private lemma arithmetic {x y z r M n : ℝ} (hm : 0 ≤ M)
    (hx : 0 ≤ x) (h : x ≤ y + 2*z)
    (hy : y^2 * M ≤ 48*n*r) (hz : z^2 * M ≤ 5808*n*r) :
    x^2 * M ≤ 50000*n*r := by
  have i : x^2 ≤ 2*y^2 + 8*z^2 := by
    linarith [sq_nonneg (y-2*z), pow_le_pow_left₀ hx h 2]
  have j : 0 ≤ y^2 * M := by positivity
  linarith [mul_le_mul_of_nonneg_right i hm]

private theorem obtain_at {δ : ℝ} {A : ℕ} (h : ∀ n ≥ m, WeakAt C s d a n)
    (hs : 0 < s) (hd : 0 < d) (hed : d ≤ min (δ/6) (min (s/16) (s^2/1000)))
    (hN : 0 < N) (hm : N ≤ m) (ha : 24 ≤ a*N)
    (hA : N ≤ A) (hA' : 5808*(N:ℝ) ≤ (s/4)^2*A) :
    PermSeedAt C (s^2/48) δ A (50000*N) m := by
  classical
  intro r hr har I J _ _ hi hj P l hl
  have : Nonempty I := Nat.card_pos_iff.mp (by rw [hi]; positivity) |>.1
  have : Nonempty J := Nat.card_pos_iff.mp (by rw [hj]; positivity) |>.1
  let L := left J I
  let R := right J I
  let t := insert (Walsh.wave hi) l
  let k := insert P ((Walsh.tests hj).image L.mat)
  have ht : (t.image R.mat).card ≤ 2^(4*((r+m)/N+1)) :=
    Finset.card_image_le.trans ((Finset.card_insert_le ..).trans (small_list hN hA hl))
  have hk : k.card ≤ 2^(r+1) := calc
    _ ≤ (Walsh.tests hj).card + 1 := (Finset.card_insert_le ..).trans
      (Nat.add_le_add_right Finset.card_image_le 1)
    _ ≤ _ := by
      rw [pow_succ]
      have := Walsh.card_tests hj
      have : 2^1 ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) hr
      omega
  obtain ⟨E, F, hf, hf1, hf2⟩ := (h (r+m) (by omega)).smooth_seed
    (R := Unit) hd hN (by omega) ha (by rw [Nat.card_prod, hj, hi, pow_add])
    (by simpa using (by omega : N ≤ r+m)) ht
    (fun _ _ => k) (fun _ => r+1) (fun _ _ => hk) (fun _ _ h => False.elim (h rfl))
  have cheap g (hg : g ∈ k) : F.moved2 g ^ 2 * m ≤ 48 * N * (r:ℝ) := by
    have i := hf2 () false g hg
    push_cast at i
    have j : (N:ℝ) ≤ N * (r:ℝ) :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast hr)
    linarith only [i, j, show 0 ≤ F.moved2 g ^ 2 * (r:ℝ) by positivity]
  have list g (hg : g ∈ t) : (R.focus F).moved2 g ≤ 6*d := by
    rw [moved2_focus]
    exact hf1 _ (Finset.mem_image_of_mem _ hg)
  have hl' : (L.focus F).switch ^ 2 * m ≤ 5808 * N * (r:ℝ) := by
    obtain ⟨g, hg, hz⟩ := Walsh.switch_test hj (hf.range.l2.focus L)
    rw [moved2_focus] at hz
    have i := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (nd2_nonneg ..) hz 2) (Nat.cast_nonneg (α := ℝ) m)
    have j := cheap _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem L.mat hg))
    unfold switch
    linarith only [i, j]
  have hsL : (L.focus F).switch ≤ s/4 := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hN.trans_le hm : (0:ℝ) < (m:ℝ))
    refine hl'.trans ?_
    calc
      _ ≤ (s/4)^2 * A * (r:ℝ) := by gcongr
      _ ≤ _ := by rw [mul_assoc]; gcongr; exact_mod_cast har
  simp only [le_min_iff] at hed
  have hsR : s/2 ≤ (R.focus F).switch := by
    linarith only [hed.2.1, hsL, hf.switch, switch_lr hf.range.l2]
  refine ⟨_, R.focus_pos hf.pos, R.focus F, hf.range.focus R, ?_, ?_, ?_⟩
  · exact width_lower hi (hf.range.focus R) hs hsR
      (list _ (Finset.mem_insert_self ..)) hed.2.2
  · exact arithmetic (by positivity) (moved2_nonneg ..) (externalize hf.range.l2 P)
      (cheap _ (Finset.mem_insert_self ..)) hl'
  intro g hg
  exact (list g (Finset.mem_insert_of_mem hg)).trans (by linarith only [hed.1])

public theorem UniformWeak.permSeed {p : ClassPred} (h : UniformWeak p) :
    UniformPermSeed p := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s^2/48, by positivity, ?_⟩
  intro δ hδ
  let d := min (δ/6) (min (s/16) (s^2/1000))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨a, ha, hw⟩ := h d hd
  obtain ⟨N, hN⟩ := exists_nat_gt (24/a)
  have hn : 0 < N := by exact_mod_cast (lt_trans (by positivity : 0 < 24/a) hN)
  obtain ⟨A, hA⟩ := exists_nat_gt (max (N:ℝ) (5808*N/(s/4)^2))
  rw [max_lt_iff, div_lt_iff₀' (by positivity)] at hA
  have hnA : N < A := by exact_mod_cast hA.1
  refine ⟨A, hn.trans hnA, 50000*N, by positivity, ?_⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 hw
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop M]
    with m hm hm' C _ _ _ _ hp
  exact obtain_at (fun n hmn => hM n (hm'.trans hmn) C hp) hs hd le_rfl hn hm
    ((div_lt_iff₀' ha).mp hN).le hnA.le hA.2.le

end OAI.NumberTheory.Langlands.Separation
