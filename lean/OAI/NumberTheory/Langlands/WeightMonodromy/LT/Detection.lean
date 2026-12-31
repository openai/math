module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Powered
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Windows
public import OAI.NumberTheory.Langlands.LField.Basic
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Desk
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Seasons
import OAI.NumberTheory.Langlands.TranslatesBasic
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# Consequence of the detector for long tests

We don't need semisimplicity or a prior supply of algebraic powers.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands

open _root_.Polynomial _root_.Filter

/-!
Every spectral value contributing to power sums must be a root of
any recurrence (characteristic zero).
-/

section Moment

variable {L : Type} [Field L] [CharZero L]

private lemma via_pairing (s : Multiset L) (p : L[X])
    (h : ∀ q : L[X], (s.map (fun z => p.eval z * q.eval z)).sum = 0)
    {z} (hz : z ∈ s) : p.IsRoot z := by
  classical
  let q := ∏ x ∈ s.toFinset.erase z, (X - C x)
  have hit : q.eval z ≠ 0 := by
    simp only [q, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun _ hx => sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hx)))
  have miss x (hx : x ∈ s) (hne : x ≠ z) : q.eval x = 0 := by
    simp only [q, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (show x ∈ s.toFinset.erase z by simp [hx, hne]) (sub_self _)
  specialize h q
  rw [Finset.sum_multiset_map_count, Finset.sum_eq_single_of_mem z
    (Multiset.mem_toFinset.mpr hz), nsmul_eq_mul] at h
  · have : (s.count z : L) ≠ 0 := by exact_mod_cast (Multiset.count_pos.mpr hz).ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left this)).resolve_right hit
  · intro x hx hne
    rw [miss _ (Multiset.mem_toFinset.mp hx) hne, mul_zero, smul_zero]

theorem moment_root (s : Multiset L) (p : L[X])
    (h : ∀ i, ∑ j ∈ p.support,
      p.coeff j * (s.map (fun z => z^(i+j))).sum = 0)
    {z} (hz : z ∈ s) : p.IsRoot z := by
  classical
  apply via_pairing s p _ hz
  have e (f : L[X]) (x) : f.eval x = ∑ i ∈ f.support, f.coeff i * x^i :=
    eval_eq_sum
  simp only [Finset.sum_multiset_map_count, nsmul_eq_mul] at h ⊢
  intro q
  refine Eq.trans ?_ (Finset.sum_eq_zero (s := q.support)
    (fun i _ => show q.coeff i * _ = 0 from mul_eq_zero_of_right _ (h i)))
  simp_rw [Finset.mul_sum, Finset.sum_comm (t := s.toFinset)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [e q]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e p, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring

end Moment

private lemma recurrence {G K : Type} [Group G] [TopologicalSpace G] [NormedField K]
    (R : Rows G K) (φ : G) (i : ℕ) :
    let μ := minpoly K (R.act φ)
    ∑ j ∈ μ.support, μ.coeff j * R.coeff (φ^(i+j)) = 0 := by
  intro μ
  have h : aeval (R.act φ) μ = 0 := minpoly.aeval ..
  rw [μ.as_sum_support_C_mul_X_pow, map_sum] at h
  simp only [map_mul, map_pow, aeval_C, aeval_X, ← Algebra.smul_def] at h
  simp_rw [← map_pow R.act] at h
  have h' := LinearMap.congr_fun h (R.row 1)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, R.act_row, mul_one, LinearMap.zero_apply] at h'
  have w := congrArg (fun x => x ⬝ᵥ R.gram (R.row (φ^i))) h'
  simpa only [sum_dotProduct, smul_dotProduct, R.dot_gram, smul_eq_mul, zero_dotProduct,
    ← pow_add, add_comm i] using w

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {V : FRep (QpBar p) (AbsGal F)} {v : FinPlace F} {x : QpBar p}
  {σ : AlgClosure ℚ →+* QpBar p} {E : LField}

private lemma moment_bridge (i : ℕ) :
    ((V.aFrobRoots v).map (fun z => z^i)).sum = V.char (v.aFrob^i) := by
  exact V.powerSum_roots v.aFrob i

private lemma nz_char (hx : x ∈ V.aFrobRoots v) : V.char ≠ 0 := by
  intro h
  have t := moment_bridge (V := V) (v := v) 0
  rw [h] at t
  rw [show V.aFrobRoots v = 0 from by simpa using t] at hx
  simp at hx

private lemma caught (d : Desk V.char σ E) (hx : x ∈ V.aFrobRoots v) :
    ((minpoly d.K (d.R.act v.aFrob)).map d.j).IsRoot x := by
  apply moment_root _ _ _ hx
  intro i
  simp only [support_map_of_injective _ d.j.injective, coeff_map, moment_bridge]
  rw [← mul_right_inj' ((map_ne_zero σ).mpr ((map_ne_zero E.emb).mpr d.nz))]
  rw [mul_zero, Finset.mul_sum]
  simp_rw [mul_left_comm (σ (E.emb d.γ)), ← d.coeff, ← map_mul, ← map_sum]
  rw [recurrence, map_zero]

open Real

private lemma seasons [WeilHeightFacts] (d : Desk V.char σ E) (C : ℝ)
    (budget : ∀ᶠ w in degreeOne F,
      (∃ x, V.aFrobTrace w = σ (E.emb x)) ∧ weilHeight (V.aFrobTrace w) ≤ log w.q ^ C) :
    ∃ k : ℕ, ∀ᶠ w in degreeOne F,
      Cheap d.c (scan d.R w) (log w.q ^ k) (log w.q ^ k) ∧
      ∀ m : ℕ, 0 < m → IsIntegral ℤ (m * V.aFrobTrace w) →
        Cheap d.c (scan d.R w) (log m) (log w.q ^ k) := by
  obtain ⟨k, h⟩ := d.poly C
  refine ⟨k, ?_⟩
  filter_upwards [budget, tendsto_log_q_degreeOne.eventually h] with w b lim
  obtain ⟨⟨x, e⟩, low⟩ := b
  obtain ⟨house, m, pos, small, int⟩ := lim _ _ e low
  have : 0 ≤ log w.q := log_nonneg (by exact_mod_cast w.one_lt_q.le)
  have := pow_nonneg this k
  rw [scan, d.local_eq e]
  have ok : Cheap d.c (d.c.emb (d.γ * x)) (log w.q ^ k / 2) (log w.q ^ k) :=
    cheap_emb d.c pos int house small (by linarith)
  refine ⟨ok.mono (by linarith) le_rfl, fun n np hi => ?_⟩
  rcases le_total (log w.q ^ k / 2) (log n) with h|h
  · exact ok.mono h le_rfl
  · exact cheap_emb d.c np (d.preserve e n hi) house le_rfl (by linarith)

theorem Detector.detection [WeilHeightFacts] (det : Detector) : Detection := by
  intro F _ _ p _ V hc hf hb late v reg x hx
  obtain ⟨σ, K, finite, C, budget⟩ := hb
  have h := FrobeniusFunction.of_char hc hf
  obtain ⟨E, large, ⟨d⟩⟩ := ((eventually_ge_atTop (⟨K, finite⟩:LField)).and
    (eventually_desk σ h (nz_char hx))).exists
  have reg' : RegularTest d.R v := by
    refine ⟨d.finite h, fun w e => ⟨(reg w e).1, fun i hi => d.ker _ (fun g => ?_)⟩⟩
    have hi' : V.ρ (w.loc.galMap.toMonoidHom i) = 1 := (reg w e).2 i hi
    rw [FRep.char, map_mul, hi', mul_one]
    rfl
  obtain ⟨δ, hδ, sharp, win⟩ := late
  rw [traceWidth, ← d.rank h] at sharp
  have ds := seasons d C
  obtain ⟨k, hk⟩ := ds (budget.mono (by
    rintro w ⟨⟨z, hz, e⟩, low⟩
    obtain ⟨y, rfl⟩ := LField.mem_subfield.mp (show z ∈ E.subfield from large hz)
    exact ⟨⟨_, e⟩, low⟩))
  refine (det.bounds (c := d.c) reg' (.all ⟨k, hk.mono (fun _ a _ => a.1)⟩)
    hδ sharp (.poly k (win.mp ?_)) d.j (caught d hx)).1
  exact fun ε he => ⟨_, he, hk.mono (by
    rintro w a ⟨m, pos, lim, int⟩
    exact (a.2 m pos int).mono lim le_rfl)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
