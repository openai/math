module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ExtractSpec
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Interface

/-!
# Final extraction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open Amp _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp Filter

variable {D : Desk} {h : ℕ} {ρ : ℝ}
open AddMonoidAlgebra
variable {F : ℤ[PairN]} {n N : ℕ}

private lemma Flight.total (f : Flight D F h ρ)
    (w : ℕ → ℝ) (hw : ∀ i, w i - 1 = w (i + 1))
    (J : ∀ i, D.Cut (w i))
    (step : ∀ i, J (i + 1) = (D.hop F h 1 _ _).push (J i))
    (rat : ∀ i ≤ N, (D.E (w i)).Rational (J i))
    (q : Nat.Primes) {i d : ℕ} (hle : i + d ≤ N) {b : ℝ} (hb : w i - d = b) :
    f.loss q d (w i) b (J i) ≤
      ∑ j ∈ Finset.range d, f.loss q 1 (w (i + j)) (w (i + j + 1)) (J (i + j)) := by
  induction d generalizing i with
  | zero =>
    have : b = w i := by simp [← hb]
    simp [this, f.zero]
  | succ d ih =>
    have hc : w (i + 1) - d = b := by rw [← hw]; push_cast at hb; linarith
    apply le_trans (f.chain (hw i) hc (rat i (by omega)))
    rw [← step, Finset.sum_range_succ', add_comm, Nat.add_zero]
    apply add_le_add_left
    refine (ih (by omega) hc).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [show i + 1 + j = i + (j + 1) by omega]

private lemma Desk.ht_nonpos [AxesAPI] {a : ℝ} (ha : 0 ≤ a) (U : D.Cut a) :
    D.ht a U ≤ 0 :=
  EReal.toReal_nonpos ((AxesAPI.law D.r ha).neutral.nonpos U)

private lemma Flight.obstacle [AxesAPI] [LoadAPI]
    (f : Flight D F h ρ) (hf : Auxiliary h F) (K : GField)
    {l : List (Option K)} {z : K} (fac : integerForm K F = assemble l z)
    (hl : l.length = h) (hz : IsUnit z)
    (P : Finset Nat.Primes) (d : Nat.Primes → ℕ) (hn : 1000 ≤ n)
    (hp : ∀ q ∈ P, D.Compare n ρ q ∧ BlockOK n F h q (d q))
    {C : ℝ} (many : C + 4 < ∑ q ∈ P, reward ρ q / d q)
    (hN : n ≤ N) (dvd : n * h ∣ N)
    (sample : D.sample n C N) :
    ∃ y ∈ l, ∃ m : ℝ, 3 * (N : ℝ) < m ∧ ∃ U,
      D.Cheap m U ∧ (D.E m).Rational U ∧ D.Bond n N m U ∧ D.atJet m U K y := by
  obtain ⟨m, U, hm, cheap, rat, low, al, bond⟩ := sample
  by_cases he : ∃ y ∈ l, D.atJet m U K y
  · obtain ⟨y, hy, hy'⟩ := he
    exact ⟨y, hy, m, hm, U, cheap, rat, bond, hy'⟩
  push Not at he
  exfalso
  let w : ℕ → ℝ := Nat.rec m (fun _ a => a - 1)
  have hw (i) : w i - 1 = w (i + 1) := rfl
  have hN' : (1000 : ℝ) ≤ N := by exact_mod_cast hn.trans hN
  have wn (i) (hi : i ≤ N) : (N : ℝ) ≤ w i := by
    have ww : ∀ j, w j = m - j := by
      intro j; induction j with
      | zero => rw [Nat.cast_zero, sub_zero]; rfl
      | succ j ih => rw [← hw, ih, Nat.cast_succ]; ring
    rw [ww]
    linarith only [hm, hN', (Nat.cast_le (α := ℝ)).mpr hi]
  let J : (i : ℕ) → D.Cut (w i) :=
    Nat.rec U (fun i V => (D.hop F h 1 (w i) (w (i+1))).push V)
  have step (i) : J (i + 1) = (D.hop F h 1 _ _).push (J i) := rfl
  have inv (i) (hi : i ≤ N) : D.Bond n N (w i) (J i) ∧ D.align (w i) m 1 (J i) U ∧
      D.rk (J i) = D.rk U ∧ (D.E (w i)).Rational (J i) := by
    induction i with
    | zero => exact ⟨bond, al, rfl, rat⟩
    | succ i ih =>
      obtain ⟨bi, ai, ri, rati⟩ := ih (by omega)
      obtain ⟨bs, as', rs⟩ := LoadAPI.step hf K fac hl hz D (hw i)
        (by linarith only [hN', wn i (by omega)]) bi ai he
      exact ⟨bs, as', rs.trans ri, (f.step (hw i) rati _ (step i) rs).1⟩
  have dp q hq := (hp q hq).2.dvd.trans dvd
  have npos : 0 < N := by omega
  have rk i hi := (inv i hi).2.2.1
  have rt i hi := (inv i hi).2.2.2
  refine obstruction npos P d (fun q hq => ⟨Nat.pos_of_dvd_of_pos (dp q hq) npos, dp q hq⟩)
    (r := D.rk U) cheap.pos many
    (fun i => D.ht _ (J i)) (fun i q => f.loss q 1 (w i) (w (i + 1)) (J i))
    ?_ low (Desk.ht_nonpos ((Nat.cast_nonneg _).trans (wn _ le_rfl)) _) ?_
  · intro i hi
    rw [← rk i hi.le]
    exact (f.step (hw i) (rt i hi.le) _ (step i) (by rw [rk _ hi, rk i hi.le])).2 P
  · intro q hq i hi
    have hi' : i ≤ N := by omega
    have ⟨cmp, ok⟩ := hp q hq
    have bound := ok.large.trans (Nat.le_of_dvd npos (dp q hq))
    rw [← rk i hi']
    exact (f.hit hn cmp (by exact_mod_cast bound) (wn i hi') (rt i hi')
      (inv i hi').1 rfl ok).trans (f.total w hw J step rt q hi rfl)

variable [AxesAPI] [LoadAPI] [OpenAPI]

private def Success (D : Desk) (n : ℕ) (K : GField) (y : Option K) (N : ℝ) :=
  ∃ m, 3 * N < m ∧ ∃ U,
    D.Cheap m U ∧ (D.E m).Rational U ∧ D.Bond n N m U ∧ D.atJet m U K y

private lemma get_success (hn : 1000 ≤ n) {C : ℝ}
    (sample : ∀ N : ℝ, (n : ℝ) ≤ N → D.sample n C N)
    (hp : 0 < ρ) (hs : ρ < 1 / 10^4)
    {σ : Set Nat.Primes} (plenty : Plentiful σ)
    (cmp : ∀ᶠ q in cofinite, q ∈ σ → D.Compare n ρ q) :
    ∃ K y, ∃ᶠ N in atTop, Success D n K y N := by
  have hn' : 0 < n := by omega
  obtain ⟨h, F, hf, P, d, hp', many⟩ :=
    arm plenty (S := {q | D.Compare n ρ q}) cmp hn' hp (C + 4)
  obtain ⟨K, l, z, fac, hl, hz⟩ := hf.factor
  let L := {x // x ∈ l}
  have : Finite L := l.finite_toSet
  have fr : ∃ᶠ N in atTop, ∃ y : L, Success D n K y.val N := by
    obtain ⟨f⟩ := OpenAPI.flight D hf hp hs
    refine frequently_atTop.mpr fun B => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (max B (n : ℝ))
    let N := k * (n * h)
    have hN : max B (n : ℝ) ≤ (N : ℝ) :=
      hk.le.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right k (Nat.mul_pos hn' hf.pos)))
    obtain ⟨hB, hN'⟩ := max_le_iff.mp hN
    obtain ⟨y, hy, h⟩ := f.obstacle hf K fac hl hz P d hn hp' many
      (Nat.cast_le.mp hN') (dvd_mul_left ..) (sample _ hN')
    exact ⟨_, hB, ⟨y, hy⟩, h⟩
  obtain ⟨y, hy⟩ := frequently_exists.mp fr
  exact ⟨_, _, hy⟩

variable [WindowAPI] [SampleAPI]

private lemma get_point (D : Desk) {σ : Set Nat.Primes} (plenty : Plentiful σ)
    (ret : ∀ n : ℕ, 0 < n → ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 10^4 ∧
      ∀ᶠ q in cofinite, q ∈ σ → D.Compare n ρ q) :
    Point (Nat.card D.G) D.S.r σ := by
  obtain ⟨n, hn, C, sample⟩ := SampleAPI.get D
  obtain ⟨ρ, hp, hs, cmp⟩ := ret n (by omega)
  obtain ⟨K, y, fr⟩ := get_success hn sample hp hs plenty cmp
  rw [frequently_atTop] at fr
  obtain ⟨x, hx, rfl, hsize⟩ := WindowAPI.sizes D K y (fun c => by
    obtain ⟨N, hN, m, hm, U, h, -, -, hj⟩ := fr (c/3)
    exact ⟨m, by linarith only [hN, hm], U, h, hj⟩)
  apply PointCount.point_of_mass hsize
  filter_upwards [PointCount.almost_unit hx, cmp] with q unit cmp' hq
  obtain ⟨N, hN, m, hm, U, h, rat, bond, hj⟩ := fr (q.val * (n : ℝ))
  exact OpenAPI.mass D hn hp hs (cmp' hq) hN hm rat h.pos bond K x hj unit

theorem extractProof : ExtractAPI where
  point {B} _ {s} r {G} _ _ S σ good away plenty ret1 ret2 := by
    obtain ⟨W, hW, back⟩ := ret1 eta eta_pos (by norm_num [eta, xi, beta])
    obtain ⟨R₀, h₀⟩ := eventually_atTop.1 ret2
    have far : ∀ᶠ M : ℝ in atTop, ∀ (i j : G), i ≠ j →
        2 * (Nat.card G : ℝ) < M * |S.δ i - S.δ j| := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      filter_upwards [eventually_gt_atTop (2 * (Nat.card G : ℝ) / |S.δ i - S.δ j|)] with M h ne
      exact (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (good.inj.ne ne)))).mp h
    obtain ⟨M, hfar, hM, hM'⟩ := (far.and ((eventually_ge_atTop (eta⁻¹)).and
      (eventually_ge_atTop R₀))).exists
    have Mp := (inv_pos.mpr eta_pos).trans_le hM
    obtain ⟨p, hp, -, R, c, hR, hc, U, hu⟩ := back M Mp
    have sep (i j) (ne : i ≠ j) :
        2 * (Nat.card G * R) < |c * S.δ i - c * S.δ j| := by
      rw [← mul_sub, abs_mul, ← mul_assoc]
      refine (mul_lt_mul_of_pos_right (hfar i j ne) (Mp.trans_le hR)).trans_le ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    let D : Desk := {
      B := B, s := s, G := G, r := r, S := S, good := good, p := p
      away := fun e => away (e ▸ hp)
      R := R, big := hM.trans hR, c := c, sep := sep
      W := W, W_ge := by exact_mod_cast hW
      returns := ⟨_, by simpa using inv_anti₀ (inv_pos.mpr eta_pos) hM, U, hu⟩
    }
    exact get_point D plenty (h₀ R (hM'.trans hR) p hp c)

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
