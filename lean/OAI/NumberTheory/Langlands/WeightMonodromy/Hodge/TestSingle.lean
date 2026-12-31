module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Tests
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Testing with single stages

Turn the availability of arbitrarily accurate archives at one
stage into tests as required for local admissibility. This
allows the arithmetic verification to work one stage at a time;
in W we only need arbitrarily large orders with good stages
at arbitrarily high precisions (non-uniform in the order).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open Filter

/-- W depth proportions at one stage. -/
structure Stage.IsW (s : Stage) (C k n : ℕ) : Prop where
  b : s.b = C * k * n * s.m
  ky : s.b - s.ky = (k - 1) * n * s.m
  kx : s.kx = s.ky

/-- E depth proportions. -/
structure Stage.IsE (s : Stage) (c l κ : ℕ) : Prop where
  b : s.b = κ * s.m
  ky : s.ky = (κ - l) * s.m
  kx : s.kx = (κ - l - c) * s.m

theorem Stage.exists_W {C k n m : ℕ}
    (hC : 10 < C) (hk : 1 < k) (hn : 0 < n) (hm : 2 ≤ m) :
    ∃ s : Stage, s.m = m ∧ s.IsW C k n := by
  have hm' : 0 < m := by omega
  have h : (k - 1) * n * m < C * k * n * m :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (show k - 1 < k by omega) (Nat.le_mul_of_pos_left _ (by omega))) hn) hm'
  have : 0 < (k - 1) * n * m := Nat.mul_pos (Nat.mul_pos (by omega) hn) hm'
  exact ⟨⟨_, _, _, _, hm, Nat.sub_pos_of_lt h, le_rfl, by omega⟩, rfl, rfl, Nat.sub_sub_self h.le, rfl⟩

theorem Stage.exists_E {c l κ m : ℕ}
    (hl : 0 < l) (hk : l + c < κ) (hm : 2 ≤ m) :
    ∃ s : Stage, s.m = m ∧ s.IsE c l κ := by
  have hm' : 0 < m := by omega
  exact ⟨⟨_, κ * m, (κ - l - c) * m, (κ - l) * m,
    hm, Nat.mul_pos (by omega) hm', Nat.mul_le_mul_right _ (by omega),
    Nat.mul_lt_mul_of_pos_right (by omega) hm'⟩, rfl, rfl, rfl, rfl⟩

/-- Arithmetic ability at a given stage and error budget. -/
abbrev Store := ∀ {p : ℕ} [Fact p.Prime], Blocks p → Stage → ℝ → Prop

/-- Availability along a run with errors going to zero. -/
def Store.arsenal (a : Store) : Arsenal :=
  fun B r => ∃ ε : ℕ → ℝ, Tendsto ε r.u.f (nhds 0) ∧ ∀ i, a B (r.s i) (ε i)

namespace Store

open UFrame

private def grid : UFrame ℕ :=
  ⟨(omega.prod omega).ultra.map (fun z => Nat.pair z.1 z.2)⟩

private theorem grid_ok {P : ℕ → ℕ → Prop} (h : ∀ᶠ i in atTop, ∀ᶠ j in atTop, P i j) :
    ∀ᶠ z in grid.f, P z.unpair.1 z.unpair.2 := by
  change ∀ᶠ i in omega.f, ∀ᶠ j in omega.f, P (i.pair j).unpair.1 (i.pair j).unpair.2
  simpa only [Nat.unpair_pair] using
    (h.filter_mono omega_le_atTop).mono fun _ hi => hi.filter_mono omega_le_atTop


variable {p : ℕ} [Fact p.Prime] (a : Store) (B : Blocks p)

/-- Testing W using two-level choice. -/
theorem testedW
    (h : ∀ C k : ℕ, 10 < C → 1 < k → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      ∀ M : ℕ, ∃ s : Stage, M ≤ s.m ∧ s.IsW C k n ∧ a B s ε) :
    TestedW a.arsenal B := by
  intro C k hC hk
  choose n hn hn' using fun i : ℕ => h C k hC hk (1 / (i + 1 : ℝ)) (by positivity) i
  choose s hm hs ha using hn'
  let f z := (Nat.unpair z).1
  let g z := (Nat.unpair z).2
  have tf : Tendsto f grid.f atTop :=
    tendsto_atTop.2 fun b => grid_ok (P := fun i _ => b ≤ i)
      ((eventually_ge_atTop b).mono fun _ hi => .of_forall fun _ => hi)
  have huge (b : ℕ → ℕ) : ∀ᶠ z in grid.f, b (f z) ≤ (s (f z) (g z)).m :=
    grid_ok (P := fun i j => b i ≤ (s i j).m)
      (.of_forall fun i => (eventually_ge_atTop (b i)).mono fun j hj => hj.trans (hm i j))
  have mb i j : (s i j).m ≤ (s i j).b := by
    rw [(hs i j).b]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
      (Nat.zero_le i |>.trans_lt (hn i)))
  have tm : Tendsto (fun z => (s (f z) (g z)).m) grid.f atTop :=
    tendsto_atTop_mono' _ (huge id) tf
  refine ⟨⟨grid, _, tm, tendsto_atTop_mono (fun _ => mb _ _) tm⟩,
    n ∘ f, ?_, _, tendsto_one_div_add_atTop_nhds_zero_nat.comp tf, fun z => ha _ _⟩
  exact ⟨tendsto_atTop_mono (fun _ => (hn _).le) tf, fun t => huge (t ∘ n),
    fun _ => (hs _ _).b, fun _ => (hs _ _).ky, fun _ => (hs _ _).kx⟩

theorem testedE (c : ℕ) (hc : 0 < c)
    (h : ∀ l κ : ℕ, 0 < l → l + c < κ → ∀ ε : ℝ, 0 < ε →
      ∀ M : ℕ, ∃ s : Stage, M ≤ s.m ∧ s.IsE c l κ ∧ a B s ε) :
    TestedE a.arsenal B := by
  refine ⟨c, hc, fun l κ hl hk => ?_⟩
  choose s hm hs ha using fun i : ℕ => h l κ hl hk (1 / (i + 1 : ℝ)) (by positivity) i
  have hi := tendsto_id'.mpr omega_le_atTop
  have mb i : (s i).m ≤ (s i).b := by
    rw [(hs i).b]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have tm := tendsto_atTop_mono hm hi
  exact ⟨⟨omega, s, tm, tendsto_atTop_mono mb tm⟩,
    ⟨fun _ => (hs _).b, fun _ => (hs _).ky, fun _ => (hs _).kx⟩,
    _, tendsto_one_div_add_atTop_nhds_zero_nat.comp hi, ha⟩

end Store
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
