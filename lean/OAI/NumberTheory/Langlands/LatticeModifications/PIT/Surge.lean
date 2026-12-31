module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Receipt
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Loan

/-!
# Vacancy via annual boxes

A stable uniform error test for a single coin. It checks against
**any** year marked input in the box; consequently passes through
diagonal selections, provided the price constraints are retained.
A surge is a double-limit protocol passing these tests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Topology

variable {I : Type} {M : Machine I} (s : Station I)

/-- Coin passes the vacancy box test. -/
def Mild (p : Lamps M) (i : I) (R ε : ℝ) {Y} (g : EntryCoin M i Y) :=
  ∀ A m, TestWord s.F (s.K i) R A m →
    Disjoint A Y → (s.K i).Before Y m.word →
    (p i).damage (put M i A Y (A ∪ Y) g) / (s.s i).unit m ≤ ε

def Still (p : Lamps M) {Y} (g : Coins M Y) :=
  ∀ R ε, 0 < R → 0 < ε → ∀ᶠ i in s.U.f, Mild s p i R ε (g i)

/-- Double sequence mild in the limit. -/
def Surge (p : Lamps M) {Y : ℕ → I → Tokens} (g : ∀ n, Coins M (Y n)) :=
  ∀ R ε, 0 < R → 0 < ε →
    ∀ᶠ n in atTop, ∀ᶠ i in s.U.f, Mild s p i R ε (g n i)

variable {s} {p : Lamps M}

theorem Mild.mono {i R ε Y} {g : EntryCoin M i Y} (h : Mild s p i R ε g)
    {R' ε'} (a : R' ≤ R) (b : ε ≤ ε') : Mild s p i R' ε' g :=
  fun A m t d e => (h A m (t.mono a) d e).trans b

theorem Still.vacant {Y} {g : Coins M Y} (h : Still s p g) : Vacant s p g := by
  intro A m R _ _ e f
  let a := fun i => put M i (A i) _ (A i ∪ Y i) (g i)
  have d : Tendsto (fun i => (p i).damage (a i) / s.unit m i) s.U.f (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ l => Eventually.of_forall fun i =>
      l.trans_le (div_nonneg ((p i).damage_nonneg _) ((s.s i).unit_pos _).le),?_⟩
    intro c u
    filter_upwards [h (max R 1) _ (lt_max_of_lt_right zero_lt_one) (half_pos u),
      e,f.disj,f.before] with i k t j b
    exact (k _ _ (t.1.mono (le_max_left ..)) j b).trans_lt (half_lt_self u)
  have small (X : ∀ i, (p i).C) (k : ∀ i, (p i).ν (X i) ≤ (p i).damage (a i)) :
      Small s p m X :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds d
      (fun i => div_nonneg ((p i).ν_nonneg _) ((s.s i).unit_pos _).le)
      (fun i => div_le_div_of_nonneg_right (k i) ((s.s i).unit_pos _).le)
  exact ⟨small _ fun i => (p i).ker_le_damage _, small _ fun i => (p i).coker_le_damage _⟩

/-- Protocol holds when widths grow sufficiently slowly. -/
def Sluggish (U : UFrame I) (P : (I → ℕ) → Prop) :=
  ∃ m, Tendsto m U.f atTop ∧ ∀ k, Tendsto k U.f atTop → k ≤ᶠ[U.f] m → P k

namespace Sluggish

variable {U : UFrame I} {P Q : (I → ℕ) → Prop}

theorem mono (h : Sluggish U P) (e : ∀ k, Tendsto k U.f atTop → P k → Q k) : Sluggish U Q := by
  obtain ⟨m,a,b⟩ := h
  exact ⟨m,a,fun k g l => e k g (b k g l)⟩

theorem and (h : Sluggish U P) (e : Sluggish U Q) : Sluggish U (fun k => P k ∧ Q k) := by
  obtain ⟨m,a,b⟩ := h
  obtain ⟨n,c,d⟩ := e
  refine ⟨fun i => min (m i) (n i),?_,fun k g l =>
    ⟨b k g (l.mono fun _ t => t.trans (min_le_left ..)),
     d k g (l.mono fun _ t => t.trans (min_le_right ..))⟩⟩
  exact tendsto_atTop.2 fun t =>
    (((tendsto_atTop.1 a t).and (tendsto_atTop.1 c t))).mono fun _ u => le_min u.1 u.2

theorem exists_growing (h : Sluggish U P) : ∃ k, Tendsto k U.f atTop ∧ P k :=
  h.imp fun _ e => ⟨e.1,e.2 _ e.1 (Eventually.of_forall fun _ => le_rfl)⟩

theorem stretch [U.CI] {R : ℕ → ℕ → I → Prop}
    (h : ∀ j, ∀ᶠ n in atTop, ∀ᶠ i in U.f, R j n i) :
    Sluggish U (fun k => ∀ j, ∀ᶠ i in U.f, R j (k i) i) := by
  classical
  obtain ⟨t,a⟩ := UFrame.CI.exists_tendsto U
  let e := fun i m => ∀ j ∈ Finset.range (m+1), ∀ n ∈ Finset.range (m+1),
    (∀ᶠ l in U.f, R j n l) → R j n i
  have p (m) : ∀ᶠ i in U.f, e i m :=
    (eventually_all_finset _).mpr fun j _ => (eventually_all_finset _).mpr fun n _ =>
      if h : ∀ᶠ l in U.f, R j n l then h.mono fun _ g _ => g
      else Eventually.of_forall fun _ s => (h s).elim
  let b := fun i => Nat.findGreatest (e i) (t i)
  have good (m) : ∀ᶠ i in U.f, m ≤ b i ∧ e i (b i) := by
    filter_upwards [p m,tendsto_atTop.1 a m] with i u v
    exact ⟨Nat.le_findGreatest v u,Nat.findGreatest_spec v u⟩
  refine ⟨b,tendsto_atTop.2 fun m => (good m).mono fun _ => And.left,?_⟩
  intro k g l j
  filter_upwards [good j,l,g.eventually (h j)] with i ⟨d,p⟩ v s
  exact p j (Finset.mem_range.mpr (Nat.lt_succ_of_le d)) _
    (Finset.mem_range.mpr (Nat.lt_succ_of_le v)) s

end Sluggish

theorem Surge.still [s.U.CI] {Y : ℕ → I → Tokens} {g : ∀ n, Coins M (Y n)}
    (h : Surge s p g) :
    Sluggish s.U (fun k => Still s p (fun i => g (k i) i)) := by
  apply (Sluggish.stretch (fun j =>
    h (j+1) (1/(j+1)) (by positivity) (by positivity))).mono
  intro k _ u R ε _ d
  obtain ⟨j,t⟩ := exists_nat_gt (max R (1/ε))
  have a : R ≤ (j : ℝ)+1 :=
    (le_max_left ..).trans (t.le.trans (le_add_of_nonneg_right zero_le_one))
  have b : 1/((j : ℝ)+1) ≤ ε :=
    (div_le_iff₀' (by positivity : 0 < (j : ℝ)+1)).mpr
      ((div_le_iff₀ d).mp ((le_max_right ..).trans
        (t.le.trans (le_add_of_nonneg_right zero_le_one))))
  exact (u j).mono fun _ z => z.mono a b

theorem Surge.vacant [s.U.CI] {Y : ℕ → I → Tokens} {g : ∀ n, Coins M (Y n)}
    (h : Surge s p g) :
    Sluggish s.U (fun k => Vacant s p (fun i => g (k i) i)) :=
  h.still.mono fun _ _ => Still.vacant

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
