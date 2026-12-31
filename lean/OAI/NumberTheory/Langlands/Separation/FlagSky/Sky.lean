module

public import OAI.NumberTheory.Langlands.WordLens
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Setting for the independence argument

A sequence of slot and testing specifications (`Stage`) over a
fixed free ultrafilter. The gates required to act trivially on
the limit include arbitrary sequences of requested gates.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.Separation.FlagSky

abbrev U := UFrame.omega

universe u

structure Stage where
  C : Ac.{u}
  [abel : Abel C]
  [meas : Measured C]
  [lc : LengthComplete C]
  [ql : QLinear C]
  L : ℕ
  checks : ∀ n, Finset (Gate L n)

attribute [instance] Stage.abel Stage.meas Stage.lc Stage.ql

def Stage.Request (a : Stage) {n : ℕ} (g : Gate a.L n) : Prop :=
  g ∈ a.checks n ∨ ∃ p, g = shuffles a.L n p

structure Sample (a : Stage) where
  E : a.C
  F : WordFamily a.L E
  bounded : ∀ n, (F n).Bounded

variable {a : Stage}

namespace Sample

def Good (x : Sample a) (H : ℝ) (N : ℕ) (δ : ℝ) : Prop :=
  0 < len a.C x.E ∧
  (∀ n ≤ N, (x.F n).nd2 0 ^ 2 ≤ n*H + δ ∧
    ∀ g, a.Request g → (x.F n).moved2 g ≤ δ) ∧
  ∀ n m, n + m ≤ N → (front x.F n m + back x.F n m).nd2 (x.F (n+m)) ≤ δ

def mass (x : Sample a) : ℝ := (x.F 1).nd1 0

theorem Good.weaken {x : Sample a} {H δ ε : ℝ} {M N : ℕ}
    (h : x.Good H N δ) (hm : M ≤ N) (he : δ ≤ ε) :
    x.Good H M ε := by
  refine ⟨h.1, ?_, fun n m hl => (h.2.2 n m (hl.trans hm)).trans he⟩
  intro n hn
  obtain ⟨b,g⟩ := h.2.1 n (hn.trans hm)
  exact ⟨b.trans (by gcongr), fun _ r => (g _ r).trans he⟩

end Sample

variable {A : ℕ → Stage}

def Ready (x : ∀ i, Sample (A i)) (H : ℝ) : Prop :=
  ∀ N, ∀ ε > 0, ∀ᶠ i in U.f, (x i).Good H N ε

def Starts (A : ℕ → Stage) : Prop :=
  ∃ x : ∀ i, Sample (A i), (∃ H, Ready x H) ∧
    ∃ η > 0, ∀ᶠ i in U.f, η ≤ (x i).mass

/-- Fixed-ultrafilter diagonal. -/
theorem diagonal (H : ℝ) (p : ∀ i, Sample (A i) → ℝ → Prop)
    (mono : ∀ i x, Monotone (p i x))
    (h : ∀ N, ∀ δ > 0, ∃ x : ∀ i, Sample (A i), ∀ᶠ i in U.f, Sample.Good (x i) H N δ ∧ p i (x i) δ) :
    ∃ x : ∀ i, Sample (A i), Ready x H ∧ ∀ ε > 0, ∀ᶠ i in U.f, p i (x i) ε := by
  classical
  obtain ⟨s, -, hs, lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose x hx using fun n => h n _ (hs n)
  let P (i n : ℕ) := Sample.Good (x n i) H n (s n) ∧ p i (x n i) (s n)
  let j (i : ℕ) := Nat.findGreatest (P i) i
  have hj (n : ℕ) : ∀ᶠ i in U.f, n ≤ j i ∧ P i (j i) := by
    filter_upwards [hx n, UFrame.omega_le_atTop (eventually_ge_atTop n)] with i hi hn
    exact ⟨Nat.le_findGreatest hn hi, Nat.findGreatest_spec hn hi⟩
  let y i := x (j i) i
  have hy (N : ℕ) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in U.f, Sample.Good (y i) H N ε ∧ p i (y i) ε := by
    obtain ⟨n,hn⟩ := (lim.eventually (ge_mem_nhds he)).exists_forall_of_atTop
    filter_upwards [hj (max n N)] with i hi
    have e := hn (j i) ((le_max_left ..).trans hi.1)
    exact ⟨hi.2.1.weaken ((le_max_right ..).trans hi.1) e, mono i _ e hi.2.2⟩
  exact ⟨y, fun N ε he => (hy N ε he).mono fun _ h => h.1,
    fun ε he => (hy 0 ε he).mono fun _ h => h.2⟩

end OAI.NumberTheory.Langlands.Separation.FlagSky
