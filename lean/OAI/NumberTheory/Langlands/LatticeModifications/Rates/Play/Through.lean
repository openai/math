module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play.Split
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play.Grid

/-!
# Through-profile invariant on grids
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play

open Digit
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
local notation "R" => AinfC p
variable {V : Type*} [AddCommGroup V] [Module (AinfC p) V]
local notation "Lat" => Submodule R V
variable {ι : Type*}
local notation "All" => Submodule R (ι → V)
open Submodule

open Filter Topology

def profile (x : ι → Tile p V) : All :=
  columns (fun i ↦ (x i).L)

variable {s : ℝ} {g : Grid p s}

structure Through (g : Grid p s) (B : ι → Lat) (M : All) (x : ι → Tile p V) : Prop where
  nn : ∀ i, 0 ≤ (x i).t
  exactAt {d} : Asks s x d → ∀ᶠ n in atTop,
    Same (noise B d) (slide B (g.depths x n) M) (profile x)

variable {B : ι → Submodule (AinfC p) V} {x y : ι → Tile p V}
variable {M : Submodule (AinfC p) (ι → V)}

theorem Through.start (le : ∀ i, (x i).L ≤ B i) (hz : ∀ i, (x i).t = 0) :
    Through g B (profile x) x := by
  refine ⟨fun i ↦ (hz i).ge, ?_⟩
  intro d _
  refine .of_forall fun n ↦ ?_
  have dep : g.depths x n = 0 := by
    funext i
    rw [Grid.depths, hz i, g.zero]
    rfl
  rw [dep, profile, slide_zero B (columns_mono le)]
  rfl

theorem Through.le (hx : Through g B M x) (i : ι) : (x i).L ≤ B i := by
  classical
  obtain ⟨n,e⟩ := (hx.exactAt (Asks.zero s x)).exists
  unfold Same at e
  rw [noise_zero, slide, sup_eq_right.mpr inf_le_left] at e
  have le : profile x ≤ columns B := le_sup_left.trans_eq e.symm
  rw [profile] at le
  rw [← proj_columns i B]
  have u := map_mono (f := LinearMap.proj i) le
  rw [proj_columns] at u
  exact u

theorem Through.weaken (hx : Through g B M x)
    (h : ∀ i, Tile.Weakens s (B i) (x i) (y i)) :
    Through g B M y := by
  refine ⟨fun i ↦ (hx.nn i).trans_eq (h i).temp, ?_⟩
  intro d ask
  have ask' : Asks s x d := fun i ↦ (ask i).mono (h i).width
  rw [← g.eq (fun i ↦ (h i).temp)]
  filter_upwards [hx.exactAt ask'] with n e
  exact e.trans <| same_columns B (fun i ↦ (h i).eq (ask i).nn (ask i).lt)

variable [DecidableEq ι]

/-- Certificate left by a one-row heating; used in billing. `N` is
the column array *after* any shear. `K` is the submodule on which
the fee increment is to be computed. -/
def Stamp (g : Grid p s) (B : ι → Lat) (x y : ι → Tile p V) (j : ι)
    (δ : ℝ) (N K : All) : Prop :=
  ∃ q : ℕ → ℚ, (∀ n, 0 ≤ q n) ∧ Tendsto (fun n ↦ temp p s (q n)) atTop (𝓝 δ) ∧
    (∀ n, g.depths y n = g.depths x n + Pi.single j (q n)) ∧
    ∀ᶠ n in atTop, Same (noise B (Pi.single j (q n))) (slide B (g.depths x n) N) K

variable {i j : ι} {r loss δ : ℝ}

private theorem pack {N K : All}
    (nx : ∀ i, 0 ≤ (x i).t) (ny : ∀ i, 0 ≤ (y i).t)
    {q : ℕ → ℚ}
    (nn : ∀ n, 0 ≤ q n)
    (lim : Tendsto (fun n ↦ temp p s (q n)) atTop (𝓝 δ))
    (step : ∀ n, g.depths y n = g.depths x n + Pi.single j (q n))
    (width : ∀ d, Asks s y d → ∀ᶠ n in atTop,
      Same (noise B (Pi.single j (q n) + d)) (slide B (g.depths x n) N) K ∧
      Same (noise B d) (slide B (Pi.single j (q n)) K) (profile y)) :
    Through g B N y ∧ Stamp g B x y j δ N K := by
  constructor
  · refine ⟨ny, ?_⟩
    intro d ask
    filter_upwards [width _ ask] with n e
    have pos := spot_nonneg j (nn n)
    rw [step, slide_add B (g.nn nx n) pos]
    exact (e.1.slide pos ask.nn).trans e.2
  · refine ⟨q, nn, lim, step, ?_⟩
    filter_upwards [width _ (Asks.zero _ _)] with n e
    simpa only [add_zero] using e.1

theorem Through.heat (hx : Through g B M x)
    (h : HeatStep (B j) (x j) (y j) r δ)
    (same : ∀ k, k ≠ j → x k = y k) :
    Through g B M y ∧ Stamp g B x y j δ M (profile x) := by
  obtain ⟨ny,q,nn,lim,step⟩ :=
    g.step hx.nn h.nonneg h.temp (fun k kj ↦ by rw [same k kj])
  apply pack hx.nn ny nn lim step
  intro d ask
  obtain ⟨D,ask',-,ev⟩ := ask.extend g.pos nn lim
    (le_min h.width h.width) (lt_min h.strict h.strict) (.inl rfl)
    (fun k _ ↦ same k)
  filter_upwards [hx.exactAt ask', ev] with n e nd
  refine ⟨e.mono (noise_anti B nd), ?_⟩
  have eq : profile y = profile x := by
    unfold profile
    refine congrArg columns (funext fun k ↦ ?_)
    by_cases kj : k = j
    · subst k; exact h.eq
    rw [same k kj]
  rw [eq, profile, slide_static (q n) h.rail hx.le]
  rfl

variable [Fintype ι] [Module ℚ V] {a : ℚ}

theorem Through.move (hx : Through g B M x) (ne : i ≠ j)
    (h : MoveStep s (B i) (B j) (x i) (x j) (y i) (y j) a r loss δ)
    (same : ∀ k, k ≠ i → k ≠ j → x k = y k) :
    Through g B (M.map (shear i j a)) y ∧
    Stamp g B x y j δ (M.map (shear i j a)) ((profile x).map (shear i j a)) := by
  have cost : 0 ≤ s * loss :=
    mul_nonneg g.pos.le (by rw [← h.cmp.gap]; exact ENNReal.toReal_nonneg)
  have tempEq (k) (kj : k ≠ j) : (y k).t = (x k).t := by
    by_cases ki : k = i
    · subst k; exact h.temp_c
    rw [same k ki kj]
  obtain ⟨ny,q,nn,lim,step⟩ :=
    g.step hx.nn (cost.trans h.hot.le) h.temp_h tempEq
  apply pack hx.nn ny nn lim step
  intro d ask
  have u := (ask i).shift (by rw [add_comm]; exact h.carry) h.hot
  have ev := lim.eventually (lt_mem_nhds u)
  have cv : ∀ᶠ n in atTop, d i ≤ q n := by
    filter_upwards [ev] with n hn
    exact (temp_strictMono g.pos).le_iff_le.mp
      ((le_add_of_nonneg_left cost).trans hn.le)
  obtain ⟨D, ask', tie, nd⟩ := ask.extend g.pos nn lim h.width h.strict (.inr cv) same
  have ok : OK B i j a := ⟨ne, h.cmp.map⟩
  filter_upwards [hx.exactAt ask', nd, ev, cv] with n e en hot heat
  constructor
  · have t : g.depths x n i = g.depths x n j := congrArg (g.val n) h.tie
    rw [ok.slide_map t]
    exact (ok.same tie e).mono (noise_anti B en)
  · apply split_exact ne h.cmp hx.le (fun k ki kj ↦ congrArg _ (same k ki kj)) (ask i).nn heat
    rw [← mul_lt_mul_iff_right₀ g.pos]
    change _ < temp p s (q n - d i)
    rw [temp_sub]
    exact lt_sub_iff_add_lt.mpr hot

theorem Through.drop (hx : Through g B M x) (ne : i ≠ j)
    (h : DropStep (B i) (B j) (x i) (x j) (y i) (y j) a)
    (same : ∀ k, k ≠ i → k ≠ j → x k = y k) :
    Through g B (M.map (shear i j a)) y ∧ g.depths y = g.depths x := by
  have tempEq (k) : (y k).t = (x k).t := by
    by_cases ki : k = i
    · subst k; exact h.temp_c
    by_cases kj : k = j
    · subst k; exact h.temp_h
    rw [same k ki kj]
  refine ⟨⟨fun k ↦ (hx.nn k).trans_eq (tempEq k).symm, ?_⟩, g.eq tempEq⟩
  intro d ask
  have di := (ask i).zero g.pos h.width_c
  have dj := (ask j).zero g.pos h.width_h
  have ask' : Asks s x d := by
    intro k
    by_cases ki : k = i
    · subst k; exact ⟨(ask i).nn, .inl di⟩
    by_cases kj : k = j
    · subst k; exact ⟨(ask j).nn, .inl dj⟩
    rw [same k ki kj]
    exact ask k
  have ok : OK B i j a := ⟨ne, h.map⟩
  filter_upwards [hx.exactAt ask'] with n e
  have t : g.depths x n i = g.depths x n j := congrArg (g.val n) h.tie
  rw [g.eq tempEq, ok.slide_map t]
  refine (ok.same (di.trans dj.symm) e).trans ((drop_exact ok hx.le dj).trans ?_)
  apply same_columns B
  intro k
  by_cases ki : k = i
  · subst k
    rw [di, sink_zero, sup_eq_right.mpr (hx.le i), sup_eq_right.mpr h.carry]
  by_cases kj : k = j
  · subst k
    rw [dj, sink_zero, sup_eq_right.mpr (hx.le j), sup_eq_right.mpr h.helper]
  rw [same k ki kj]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play
