module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.NormalPairs
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit

/-!
# Diagonal closure

Countable compactness for inequalities that can be tested by the representing
sequences. In particular: within bounds, defects give a complete metric.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open Filter
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

open CAT Topology

local notation "ofR" => algebraMap ℝ (RealGerm B.U)

/-- Cost whose value on objects is evaluated from real costs. -/
@[expose] def Recorded (F : LimitState B X → RealGerm B.U) : Prop :=
  ∃ c : (i : ι) → (B.arena i) (X i) → ℝ,
    ∀ {x : StateFamily B X} {a : LimitState B X}, x.Represents a → B.eval (fun i => c i (x i)) = F a

theorem recorded_D_left (y : LimitState B X) : Recorded (fun x => D x y) :=
  ⟨fun i z => StateSpace.D z (y.rep i), fun h => h.D_eq y.represents⟩

theorem recorded_D_right (x : LimitState B X) : Recorded (D x) :=
  ⟨fun i z => StateSpace.D (x.rep i) z, fun h => x.represents.D_eq h⟩

theorem Recorded.add {F G : LimitState B X → RealGerm B.U} (h : Recorded F) (g : Recorded G) :
    Recorded (fun x => F x + G x) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨d, g⟩ := g
  exact ⟨fun i z => c i z + d i z, fun hx => by rw [Scale.eval_add, h hx, g hx]⟩

/-- Testable predicate (closed condition at the macroscopic scale). -/
@[expose] def Test (P : LimitState B X → Prop) : Prop :=
  ∃ c : (i : ι) → (B.arena i) (X i) → ℝ,
    ∀ {x : StateFamily B X} {a : LimitState B X}, x.Represents a →
    (P a ↔ Tendsto (fun i => c i (x i)) B.U (𝓝 0))

theorem Recorded.test {F : LimitState B X → RealGerm B.U} (h : Recorded F) (r : ℝ) :
    Test (fun x => F x ≤ ofR r) := by
  obtain ⟨c, H⟩ := h
  refine ⟨fun i z => max (B.weight i * c i z) r - r, ?_⟩
  intro x a hx
  beta_reduce
  rw [← H hx, Scale.eval, ← trim_eq_zero_iff, trim_sub, trim_max, sub_eq_zero,
    trim_const, max_eq_right_iff]

theorem Test.and {P Q : LimitState B X → Prop} (h : Test P) (g : Test Q) :
    Test (fun x => P x ∧ Q x) := by
  obtain ⟨c, H⟩ := h
  obtain ⟨d, G⟩ := g
  refine ⟨fun i z => max |c i z| |d i z|, ?_⟩
  intro x a hx
  beta_reduce
  rw [H hx, G hx, ← trim_eq_zero_iff, ← trim_eq_zero_iff, ← trim_eq_zero_iff, trim_max,
    trim_abs, trim_abs]
  exact ⟨fun h => by simp [h.1, h.2], fun h => by simpa using max_le_iff.mp h.le⟩

variable [UL.Free B.U]

theorem diagonal {l u : ℝ} (P : ℕ → LimitState B X → Prop) (ht : ∀ n, Test (P n))
    (h : ∀ n, ∃ x, Band l u x ∧ ∀ j ≤ n, P j x) :
    ∃ x, Band l u x ∧ ∀ j, P j x := by
  choose c hc using ht
  choose x hx hP using h
  choose y hy hyb using fun n => (hx n).exists_caps
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let charge (i : ι) (f : X i → X i) (z : (B.arena i) (X i)) : ℝ :=
    B.weight i * StateSpace.defect f z z
  have diag (n : ℕ) : ∀ᶠ i in B.U,
      |charge i id (y n i)| < r n ∧ |charge i Neg.neg (y n i)| < r n ∧
      ∀ j ∈ Finset.Iic n, |c j i (y n i)| < r n := by
    have small {g : ι → ℝ} (hg : Tendsto g B.U (𝓝 0)) :
        ∀ᶠ i in B.U, |g i| < r n :=
      hg.abs.eventually (gt_mem_nhds (by rw [abs_zero]; dsimp [r]; positivity))
    exact (small (B.eval_eq_zero_iff.mp (hy n).live.self_id)).and
      ((small (B.eval_eq_zero_iff.mp (hy n).live.self_neg)).and
        ((eventually_all_finset _).mpr fun j hj =>
          small ((hc j (hy n)).mp (hP n j (Finset.mem_Iic.mp hj)))))
  obtain ⟨n, hn, H⟩ := UL.diagonal diag
  let z : StateFamily B X := fun i => y (n i) i
  have zb : z.Caps l u := Eventually.of_forall fun i => hyb (n i) i
  have small {g : ι → ℝ} (h : ∀ᶠ i in B.U, |g i| < r (n i)) :
      Tendsto g B.U (𝓝 0) := by
    have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero_norm' (h.mono fun i hi => by simpa using hi.le) (hr.comp hn)
  have live : z.Admissible :=
    ⟨⟨l, u, zb⟩, B.eval_eq_zero_iff.mpr (small (H.mono fun _ => And.left)),
      B.eval_eq_zero_iff.mpr (small (H.mono fun _ hi => hi.2.1))⟩
  refine ⟨z.obj, live.represents.band zb, fun j => (hc j live.represents).mpr (small ?_)⟩
  filter_upwards [H, hn.eventually (eventually_ge_atTop j)] with i hi hi'
  exact hi.2.2 _ (Finset.mem_Iic.mpr hi')

theorem diagonal_seq {l u : ℝ} (P : ℕ → LimitState B X → Prop) (ht : ∀ n, Test (P n))
    (x : ℕ → LimitState B X) (hx : ∀ n, Band l u (x n))
    (h : ∀ j, ∀ᶠ n in atTop, P j (x n)) : ∃ y, Band l u y ∧ ∀ j, P j y := by
  refine diagonal P ht fun n => ?_
  obtain ⟨k, hk⟩ := ((eventually_all_finset (Finset.Iic n)).mpr (fun j _ => h j)).exists
  exact ⟨_, hx k, fun _ hj => hk _ (Finset.mem_Iic.mpr hj)⟩

/-- Completeness in the symmetrized defect within fixed caps. -/
theorem complete_D {l u : ℝ} (x : ℕ → LimitState B X) (hx : ∀ n, Band l u (x n))
    (hc : ∀ ε > (0 : ℝ), ∃ N, ∀ m ≥ N, ∀ n ≥ N, D (x m) (x n) ≤ ofR ε) :
    ∃ y, Band l u y ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, D (x n) y ≤ ofR ε ∧ D y (x n) ≤ ofR ε := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  choose N hN using fun j => hc (r j) (by dsimp [r]; positivity)
  obtain ⟨y, hy, H⟩ := diagonal_seq
    (fun j y => D (x (N j)) y ≤ ofR (r j) ∧ D y (x (N j)) ≤ ofR (r j))
    (fun _ => ((recorded_D_right _).test _).and ((recorded_D_left _).test _)) x hx (fun j =>
      eventually_atTop.mpr ⟨N j, fun n hn => ⟨hN j _ le_rfl _ hn, hN j _ hn _ le_rfl⟩⟩)
  refine ⟨y, hy, fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
  have plus : ofR (r j) + ofR (r j) ≤ ofR ε := by
    rw [← map_add]
    exact (algebraMap_strictMono _).monotone (by dsimp [r]; linarith)
  filter_upwards [eventually_ge_atTop (N j)] with n hn
  exact ⟨(D_triangle ..).trans ((add_le_add (hN j _ hn _ le_rfl) (H j).1).trans plus),
    (D_triangle ..).trans ((add_le_add (H j).2 (hN j _ le_rfl _ hn)).trans plus)⟩

omit [UL.Free B.U] in
theorem Normal.of_lim {x y : LimitState B X}
    (h : ∀ ε > (0 : ℝ), ∃ z, Normal x z ∧ D y z ≤ ofR ε ∧ D z y ≤ ofR ε) :
    Normal x y := by
  obtain ⟨z, hz, hyz, hzy⟩ := h 1 one_pos
  refine ⟨hz.toLocal.trans ⟨⟨_, hzy⟩, ⟨_, hyz⟩⟩, fun ε he => ?_, fun ε he => ?_⟩
  · obtain ⟨w, hw, _, hwy⟩ := h _ (half_pos he)
    obtain ⟨s, hs, hs'⟩ := hw.soft _ (half_pos he)
    refine ⟨s, hs, (fee_triangle hs.le x w y).trans
      ((add_le_add hs' (fee_le.trans hwy)).trans ?_)⟩
    rw [← map_add, add_halves]
  · obtain ⟨w, hw, hyw, _⟩ := h _ (half_pos he)
    obtain ⟨s, hs, hs'⟩ := hw.soft' _ (half_pos he)
    refine ⟨s, hs, (fee_triangle hs.le y w x).trans
      ((add_le_add (fee_le.trans hyw) hs').trans ?_)⟩
    rw [← map_add, add_halves]

theorem complete_here {r : LimitState B X} (x : ℕ → LimitState B X) (hx : ∀ n, Here r (x n))
    (hc : ∀ ε > (0 : ℝ), ∃ N, ∀ m ≥ N, ∀ n ≥ N, D (x m) (x n) ≤ ofR ε) :
    ∃ y, Here r y ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, D (x n) y ≤ ofR ε ∧ D y (x n) ≤ ofR ε := by
  obtain ⟨y, hy, H⟩ := complete_D x (fun n => (hx n).band) hc
  refine ⟨y, ⟨hy, .of_lim (fun ε hε => ?_)⟩, H⟩
  obtain ⟨n, h⟩ := (H ε hε).exists
  exact ⟨_, (hx n).normal, h.2, h.1⟩

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState
