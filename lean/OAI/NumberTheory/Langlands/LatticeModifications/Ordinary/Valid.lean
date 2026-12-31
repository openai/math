module

import Mathlib.Topology.Instances.Real.Lemmas
public import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Defs
import OAI.Combinatorics.Langlands.GapSup
public import OAI.NumberTheory.Langlands.UFrame.Saturation
import Mathlib.Tactic.FieldSimp

/-!
# Bounds and rigidity of ordinary validity
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ordinary

open Combinatorics.Langlands

open Filter Topology

variable {I : Type*} {X : I → Type*} [∀ i, Lattice (X i)] [∀ i, Ranked (X i)]
variable {U : UFrame I} {p d : I → ℝ} {v : ℝ} {t : ∀ i, ℕ → Set (X i)}
variable {L M : ∀ i, X i}

theorem Hits.mono (h : Hits U p t L) (e : ∀ᶠ i in U.f, L i ≤ M i) : Hits U p t M := by
  intro n ε he
  filter_upwards [h n ε he, e] with i hi hi'
  exact fun r hr ↦ (gap_anti_right hi' _).trans (hi r hr)

theorem Fits.mono (h : Fits U d v M) (e : ∀ᶠ i in U.f, L i ≤ M i) : Fits U d v L := by
  intro ε he
  filter_upwards [h ε he, e] with i hi hi'
  exact (rk_mono hi').trans hi

theorem Valid.congr (h : Valid U p d v t L) (e : ∀ᶠ i in U.f, L i = M i) :
    Valid U p d v t M :=
  ⟨h.fits.mono (e.mono fun _ h => h.ge), h.hits.mono (e.mono fun _ h => h.le)⟩

theorem Hits.inf (h : Hits U p t L) (h' : Hits U p t M) :
    Hits U p t (fun i ↦ L i ⊓ M i) := by
  intro n ε he
  filter_upwards [h n _ (half_pos he), h' n _ (half_pos he)] with i hi hi'
  intro r hr
  refine (gap_inf₂_right ..).trans ((add_le_add (hi _ hr) (hi' _ hr)).trans_eq ?_)
  ring

theorem Valid.inf_hits (h : Valid U p d v t L) (h' : Hits U p t M) :
    Valid U p d v t (fun i ↦ L i ⊓ M i) :=
  ⟨h.fits.mono (.of_forall fun _ ↦ inf_le_left), h.hits.inf h'⟩

theorem Fits.of_tendsto (hd : ∀ᶠ i in U.f, 0 < d i)
    (h : Tendsto (fun i ↦ rk (L i) / d i) U.f (𝓝 v)) : Fits U d v L := by
  intro ε he
  filter_upwards [hd, h.eventually (gt_mem_nhds (show v < v+ε by linarith))] with i hi h
  exact (div_le_iff₀ hi).mp h.le

variable [∀ i, OrderBot (X i)]

private lemma pass_rank {X : Type*} [Lattice X] [Ranked X] [OrderBot X]
    {N : ℕ} {p d B ε : ℝ} (hb : 0 < B) (he : 0 < ε) (h : N * p ≤ B * d)
    (R : Fin N → X) (x : X) (hx : ∀ j, gap (R j) x ≤ ε/B * p) :
    rk (Finset.univ.sup R) ≤ rk x + ε * d := by
  have e : gap (Finset.univ.sup R) x ≤ ε * d := by
    refine (gap_sup_left ..).trans ((Finset.sum_le_sum fun j _ => hx j).trans ?_)
    simp
    calc
      _ = ε/B * (N * p) := by ring
      _ ≤ ε/B * (B * d) := by gcongr
      _ = _ := by field_simp
  refine (rk_mono (le_sup_left (b := x))).trans ?_
  rw [gap_eq] at e
  linarith

theorem Valid.upper (h : Valid U p d v t L) : Upper U p d v t := by
  intro n B hb ε he
  have e := half_pos he
  filter_upwards [h.fits _ e, h.hits n _ (div_pos e hb)] with i hi hi'
  intro N R ht hn
  exact (pass_rank hb e hn R (L i) (fun j ↦ hi' _ (ht j))).trans (by linarith)

theorem Hits.lower (h : Hits U p t L) (lo : Lower U p d v t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, (v - ε) * d i ≤ rk (L i) := by
  have e := half_pos he
  obtain ⟨n, B, hb, hB⟩ := lo _ e
  filter_upwards [hB, h n _ (div_pos e hb)] with i hi hi'
  obtain ⟨N, R, ht, hn, hr⟩ := hi
  have := pass_rank hb e hn R (L i) (fun j ↦ hi' _ (ht j))
  linarith

theorem Valid.tendsto (h : Valid U p d v t L) (lo : Lower U p d v t)
    (hd : ∀ᶠ i in U.f, 0 < d i) :
    Tendsto (fun i ↦ rk (L i) / d i) U.f (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hd, h.hits.lower lo (half_pos he), h.fits _ (half_pos he)] with i hi l r
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(le_div_iff₀ hi).mpr l, (div_le_iff₀ hi).mpr r]

theorem Valid.tendsto_gap (h : Valid U p d v t L) (h' : Hits U p t M) (lo : Lower U p d v t)
    (hd : ∀ᶠ i in U.f, 0 < d i) :
    Tendsto (fun i ↦ gap (L i) (M i) / d i) U.f (𝓝 0) := by
  simp only [gap, sub_div, ← sub_self v]
  exact (h.tendsto lo hd).sub ((h.inf_hits h').tendsto lo hd)

theorem Valid.tendsto_rdist (h : Valid U p d v t L) (h' : Valid U p d v t M)
    (lo : Lower U p d v t) (hd : ∀ᶠ i in U.f, 0 < d i) :
    Tendsto (fun i ↦ rdist (L i) (M i) / d i) U.f (𝓝 0) := by
  simpa only [rdist, add_div, zero_add] using
    (h.tendsto_gap h'.hits lo hd).add (h'.tendsto_gap h.hits lo hd)

theorem Valid.sup (h : Valid U p d v t L) (h' : Valid U p d v t M)
    (lo : Lower U p d v t) (hd : ∀ᶠ i in U.f, 0 < d i) :
    Valid U p d v t (fun i ↦ L i ⊔ M i) := by
  refine ⟨.of_tendsto hd ?_, h.hits.mono (.of_forall fun _ ↦ le_sup_left)⟩
  simpa only [gap_eq, sub_div, sub_add_cancel, zero_add] using
    (h.tendsto_gap h'.hits lo hd).add (h'.tendsto lo hd)


/-! ## Existence, optionally in a subsystem -/

section Greedy

variable {A : Type*} [Lattice A] [Ranked A] [OrderBot A]

private lemma greedy {s : Set A} {N : ℕ} {a r : ℝ}
    (bot : 0 ≤ rk (⊥ : A))
    (bound : ∀ n ≤ N, ∀ R : Fin n → A, (∀ j, R j ∈ s) → rk (Finset.univ.sup R) ≤ r)
    (hn : r < N * a) :
    ∃ n ≤ N, ∃ R : Fin n → A, (∀ j, R j ∈ s) ∧ Pass s a (Finset.univ.sup R) := by
  by_contra! h
  have step (n) (hle : n ≤ N) :
      ∃ R : Fin n → A, (∀ j, R j ∈ s) ∧ n * a ≤ rk (Finset.univ.sup R) := by
    induction n with
    | zero =>
      exact ⟨Fin.elim0, (fun j ↦ Fin.elim0 j), by simpa⟩
    | succ n ih =>
      have hl := Nat.le_of_succ_le hle
      obtain ⟨R, hr, hh⟩ := ih hl
      obtain ⟨x, hx, hx'⟩ : ∃ x ∈ s, a < gap x (Finset.univ.sup R) := by
        simpa [Pass] using h n hl R hr
      let g : Fin (n+1) → A := Fin.cons x R
      refine ⟨g, (fun j ↦ Fin.cases hx (fun _ ↦ by simp [g, hr]) j), ?_⟩
      · have : x ⊔ Finset.univ.sup R ≤ Finset.univ.sup g :=
          sup_le (Finset.le_sup (f := g) (Finset.mem_univ 0))
            (Finset.sup_le fun j _ ↦ by
              simpa [g] using Finset.le_sup (f := g) (Finset.mem_univ j.succ))
        rw [gap_eq] at hx'
        rw [Nat.cast_succ]
        linarith [rk_mono this]
  obtain ⟨R, hr, hh⟩ := step N le_rfl
  exact hn.not_ge (hh.trans (bound N le_rfl R hr))

private lemma greedy_near {s P : Set A} {N : ℕ} {a r η : ℝ}
    (bot : 0 ≤ rk (⊥ : A)) (bp : ⊥ ∈ P) (join : ∀ x ∈ P, ∀ y ∈ P, x ⊔ y ∈ P)
    (ne : ∀ x ∈ s, ∃ y ∈ P, rdist x y ≤ η)
    (hn : r + N * η < N * a) (hη : 0 ≤ η)
    (bound : ∀ n ≤ N, ∀ R : Fin n → A, (∀ j, R j ∈ s) → rk (Finset.univ.sup R) ≤ r) :
    ∃ x ∈ P, rk x ≤ r + N * η ∧ Pass s (η + a) x := by
  let s' := {y | y ∈ P ∧ ∃ x ∈ s, rdist x y ≤ η}
  have ub : ∀ n ≤ N, ∀ R : Fin n → A, (∀ j, R j ∈ s') →
      rk (Finset.univ.sup R) ≤ r + N * η := by
    intro n hle R hr
    choose g hg hg' using fun j ↦ (hr j).2
    have : gap (Finset.univ.sup R) (Finset.univ.sup g) ≤ N * η := by
      refine (gap_sup ..).trans ((Finset.sum_le_sum fun j _ ↦
        (gap_le_rdist _ _).trans (by simpa [rdist_comm] using hg' j)).trans ?_)
      simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hη
    rw [gap_eq] at this
    refine (rk_mono (le_sup_left (b := Finset.univ.sup g))).trans ?_
    linarith [bound n hle g hg]
  obtain ⟨n, hle, R, hr, pass⟩ := greedy bot ub hn
  refine ⟨_, ?_, ub n hle R hr, ?_⟩
  · exact Finset.sup_induction bp (fun _ hx _ hy => join _ hx _ hy) (fun j _ => (hr j).1)
  · intro x hx
    obtain ⟨y, hy, e⟩ := ne _ hx
    exact (gap_triangle ..).trans
      (add_le_add ((gap_le_rdist ..).trans e) (pass y ⟨hy, x, hx, e⟩))

end Greedy

omit [∀ i, OrderBot (X i)] in
/-- Saturation from local approximate feasibility. -/
theorem exists_of_local [U.CI] {B : I → Type*} [∀ i, Nonempty (B i)] (f : ∀ i, B i → X i)
    (mono : ∀ᶠ i in U.f, Monotone (t i)) (hp : ∀ᶠ i in U.f, 0 < p i)
    (hd : ∀ᶠ i in U.f, 0 < d i)
    (h : ∀ n, ∀ ε > 0, ∀ᶠ i in U.f,
      ∃ x, rk (f i x) ≤ (v + ε) * d i ∧ Pass (t i n) (ε * p i) (f i x)) :
    ∃ x : ∀ i, B i, Valid U p d v t (fun i => f i (x i)) := by
  obtain ⟨u, -, hu, tu⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨g, tg, hg⟩ := U.diagonal (fun n ↦ h n (u n) (hu n).1)
  obtain ⟨x, hx⟩ := U.eventually_exists.mp (hg.mono (fun _ h ↦ h _ le_rfl))
  refine ⟨x, ?_, ?_⟩
  · intro ε he
    filter_upwards [hx, hd, (tu.comp tg).eventually (gt_mem_nhds he)] with i hi hd (e : u (g i) < ε)
    exact hi.1.trans (by gcongr)
  · intro n ε he
    filter_upwards [hx, hp, mono, tg.eventually (eventually_ge_atTop n),
      (tu.comp tg).eventually (gt_mem_nhds he)] with i hi hp hm hn (e : u (g i) < ε)
    exact fun x hx ↦ (hi.2 x (hm hn hx)).trans (by gcongr)

/-- Feasibility in a subsystem. For any tier and tolerance there should be
tests (in perhaps another tier) that (1) force the tests in that tier,
(2) can be approximated to arbitrary accuracy in the subsystem.
The forcing tests themselves may depend on the desired accuracy. -/
theorem Upper.exists_valid_in [U.CI] (h : Upper U p d v t)
    (mono : ∀ᶠ i in U.f, Monotone (t i)) (hp : ∀ᶠ i in U.f, 0 < p i)
    (hd : ∀ᶠ i in U.f, 0 < d i)
    (pd : ∃ C > 0, ∀ᶠ i in U.f, p i ≤ C * d i)
    (bot : ∀ᶠ i in U.f, 0 ≤ rk (⊥ : X i))
    (P : ∀ i, Set (X i)) (bp : ∀ i, ⊥ ∈ P i)
    (join : ∀ᶠ i in U.f, ∀ x ∈ P i, ∀ y ∈ P i, x ⊔ y ∈ P i)
    (force : ∀ n, ∀ ε > 0, ∃ m, ∃ δ > 0, ∀ η > 0, ∀ᶠ i in U.f, ∃ s ⊆ t i m,
      Forces s (t i n) (δ * p i) (ε * p i) ∧
      ∀ x ∈ s, ∃ y ∈ P i, rdist x y ≤ η * p i) :
    ∃ L, Valid U p d v t L ∧ ∀ i, L i ∈ P i := by
  have (i : I) : Nonempty (Subtype (P i)) := ⟨⟨_, bp i⟩⟩
  refine (exists_of_local (v := v) (fun i ↦ Subtype.val (p := P i)) mono hp hd ?_).elim
    (fun x hx => ⟨_, hx, fun i => (x i).property⟩)
  intro n ε he
  obtain ⟨C, c, hC⟩ := pd
  obtain ⟨m, δ, dpos, f⟩ := force n ε he
  obtain ⟨A, a, al⟩ : ∃ A > 0, v + ε < A * (δ / 2) := by
    obtain ⟨A, hh⟩ := exists_gt (max 0 ((v+ε)/(δ/2)))
    obtain ⟨h₀, h₁⟩ := max_lt_iff.mp hh
    exact ⟨A, h₀, (div_lt_iff₀ (by positivity)).mp h₁⟩
  let B := A + C
  have b : 0 < B := by unfold B; positivity
  let η := min (δ/2) (ε/2/B)
  have k : 0 < η := by unfold η; positivity
  filter_upwards [bot, hp, hd, hC, join, f η k, h m B b (ε/2) (by positivity)]
    with i hb hp hd hc hj hf hu
  obtain ⟨s, st, ff, near⟩ := hf
  let N := ⌈A * d i / p i⌉₊
  have Nl : A * d i ≤ N * p i := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have Nu : N * p i ≤ B * d i := by
    refine (le_of_lt (show (N : ℝ)*p i < (A * d i / p i + 1)*p i by
      exact mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity)) hp)).trans ?_
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul]
    unfold B; linarith
  have cost : (v + ε/2)*d i + N*(η*p i) ≤ (v+ε)*d i := by
    have e₁ := mul_le_mul_of_nonneg_left Nu k.le
    have hη : η * B ≤ ε/2 := (le_div_iff₀ b).mp (min_le_right ..)
    have e₂ := mul_le_mul_of_nonneg_right hη hd.le
    linarith only [e₁, e₂]
  have gap : (v + ε)*d i < N * (δ/2*p i) := by
    have e₁ := mul_lt_mul_of_pos_right al hd
    have e₂ := mul_le_mul_of_nonneg_left Nl dpos.le
    linarith only [e₁, e₂]
  obtain ⟨x, hx, hc, pass⟩ := greedy_near hb (bp i) hj near (cost.trans_lt gap)
    (by positivity) (fun n hn R hR ↦ hu n R (fun j ↦ st (hR j))
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hp.le).trans Nu))
  refine ⟨⟨x, hx⟩, hc.trans cost, ff _ (fun r hr ↦ (pass r hr).trans ?_)⟩
  have : η ≤ δ/2 := min_le_left ..
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [this]) hp.le

/-- Unconstrained feasibility. -/
theorem Upper.exists_valid [U.CI] (h : Upper U p d v t)
    (mono : ∀ᶠ i in U.f, Monotone (t i)) (hp : ∀ᶠ i in U.f, 0 < p i)
    (hd : ∀ᶠ i in U.f, 0 < d i)
    (pd : ∃ C > 0, ∀ᶠ i in U.f, p i ≤ C * d i)
    (bot : ∀ᶠ i in U.f, 0 ≤ rk (⊥ : X i)) :
    ∃ L, Valid U p d v t L := by
  refine (h.exists_valid_in mono hp hd pd bot (fun _ ↦ Set.univ) (by simp) (by simp) ?_).imp
    (fun _ => And.left)
  intro n ε he
  refine ⟨n, ε, he, fun η hη ↦ ?_⟩
  filter_upwards [hp] with i hp
  exact ⟨_, .rfl, fun _ ↦ id, fun x _ => ⟨x, trivial, by simpa using mul_nonneg hη.le hp.le⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Ordinary
