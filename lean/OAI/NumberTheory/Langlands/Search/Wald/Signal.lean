module

public import OAI.NumberTheory.Langlands.Search.Wald.Run
public import OAI.NumberTheory.Langlands.Search.Wald.Probability
public import OAI.NumberTheory.Langlands.Search.Finite

/-!
# Survival on a scan spike

A coupling argument for independent winner streams correlated with a scan. The
stream coordinates have constant covariance with the spike variables in our bin.
Subtract a small multiple of a common coordinate `C` so that they become orthogonal
to those variables. On a spike, `C` concentrates near `T`, so putting it back gives
almost the desired shift. We thus lower bound survival jointly with seeing a spike
in our bin. Pilot failure on such a spike is also negligible.

Errors are specified as numerical inequalities later checked in the asymptotic regime.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Wald
open MeasureTheory

@[expose] public section

def survival (ε : ℝ) : ℝ := 1 - Real.exp (-(ε - ε ^ 2))

/-- Spike probability scale for one bin. -/
def binMass (g n : ℕ) (z : ℝ) : ℝ :=
  pScan g n z / Fintype.card (Bin n)

/-- Spike times survival, with slack. -/
def signalMass (g n : ℕ) (ε z : ℝ) : ℝ :=
  binMass g n z * survival ε ^ (g + 1) * (1 - ε)

structure Quality (g n : ℕ) (ε z : ℝ) : Prop where
  ε_pos : 0 < ε
  ε_lt : ε < 1
  bins : 2 < B n
  large : B n ≤ ε * (T g n : ℝ)
  tiny : Real.exp (-((B n : ℝ) ^ 2) / 4) ≤ survival ε ^ (g + 1) * (ε / 2)
  error : (1 + (Fintype.card (Win g n) : ℝ)) * scanErr g n z (B n) ≤
    binMass g n z * survival ε ^ (g + 1) * (ε / 2)

end

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G : GSpace μ}
  {g n : ℕ} {b : Bin n} {ε z : ℝ} {v : Ax g → ℝ}

/-- The signal variables for one winner tuple in a fixed bin. -/
public structure Signal (G : GSpace μ) (b : Bin n) (v : Ax g → ℝ) where
  X : Win g n → G.Var
  P : Win g n → G.Var
  H : Ax g × Turn g n → G.Var
  scan : IsScan X
  diag : GSpace.Diagonal H (fun i => v i.1)
  cov (u i) : (X (b, u)).cov (H i) = v i.1 / T g n
  pilot (s) : (P s).cov (P s) ≤ 2
  pilot_cov : ∃ ρ : ℝ, 2 * B n ≤ T g n * ρ * (1 / (B n : ℝ) ^ 2) ∧
    ∀ s t, (X s).cov (P t) = ρ * overlap g n s t

public lemma binMass_nonneg (g n : ℕ) (z : ℝ) : 0 ≤ binMass g n z :=
  div_nonneg measureReal_nonneg (by positivity)

public lemma survival_pos (h : 0 < ε) (h' : ε < 1) : 0 < survival ε := by
  rw [survival, sub_pos, Real.exp_lt_one_iff, neg_lt_zero, sub_pos, sq]
  exact mul_lt_of_lt_one_right h h'

public lemma signalMass_nonneg (q : Quality g n ε z) : 0 ≤ signalMass g n ε z :=
  mul_nonneg (mul_nonneg (binMass_nonneg ..)
    (pow_nonneg (survival_pos q.ε_pos q.ε_lt).le _)) (sub_nonneg.mpr q.ε_lt.le)

namespace Signal

variable (s : Signal G b v)

/-- Success set with given starting times in the winner streams. -/
@[expose] public def success (ε z : ℝ) (start : Ax g → ℕ) : Set Ω :=
  {ω | (∃ u, target g n z ≤ s.X (b, u) ω) ∧
    wins b (fun i => s.P i ω) ∧
    ∀ a, survives (fun t => s.H (a, t) ω - drift ε (v a)) (start a) (ε - ε ^ 2)}

private def spike (z : ℝ) : Set Ω := {ω | ∃ u, target g n z ≤ s.X (b, u) ω}

private lemma spike_mass (z : ℝ) : binMass g n z ≤ μ.real (s.spike z) := by
  have : Nonempty (Bin n) := ⟨b⟩
  exact (div_le_iff₀' (Nat.cast_pos.mpr Fintype.card_pos)).mpr (s.scan.le_bins b z)

/-! ### Pilot -/

private def pilotFail (z : ℝ) : Set Ω :=
  {ω | ω ∈ s.spike z ∧ ¬ wins b (fun i => s.P i ω)}

private lemma pilot_gap (u) (t : Win g n) (h : t.1 ≠ b) :
    2 * B n ≤ T g n * (s.X (b, u)).cov (s.P (b, u)) -
      T g n * (s.X (b, u)).cov (s.P t) := by
  obtain ⟨ρ, hρ, eq⟩ := s.pilot_cov
  have pos : 0 < T g n * ρ := by
    have := B_pos' n
    exact pos_of_mul_pos_left ((by positivity : (0:ℝ) < 2 * B n).trans_le hρ)
      (by positivity)
  rw [eq, eq, ← mul_assoc, ← mul_assoc, ← mul_sub, overlap_self, overlap,
    sub_sub_cancel]
  refine hρ.trans (mul_le_mul_of_nonneg_left ?_ pos.le)
  rcases lt_or_gt_of_ne h with ht | ht
  · refine le_trans ?_ (le_abs_self _)
    linarith only [offset_bin_gap (s := t) (t := (b, u)) ht, pitch_pos g n]
  · refine le_trans ?_ (neg_le_abs _)
    linarith only [offset_bin_gap (t := t) (s := (b, u)) ht, pitch_pos g n]

private lemma pilot_error (z : ℝ) :
    μ.real (s.pilotFail z) ≤ Fintype.card (Win g n) * scanErr g n z (B n) := by
  have := G.prob
  let bad t := {ω | ∃ i, target g n z ≤ s.X i ω ∧
    B n ≤ |s.P t ω - T g n * (s.X i).cov (s.P t)|}
  have sub : s.pilotFail z ⊆ ⋃ t, bad t := by
    rintro ω ⟨⟨u, hu⟩, h⟩
    by_contra hn
    have dev (t) : |s.P t ω - T g n * (s.X (b, u)).cov (s.P t)| < B n :=
      lt_of_not_ge fun e => hn (Set.mem_iUnion.mpr ⟨t, (b, u), hu, e⟩)
    refine h ⟨u, fun t ht => ?_⟩
    linarith only [(abs_lt.mp (dev (b, u))).1, (abs_lt.mp (dev t)).2, s.pilot_gap u t ht]
  exact (measureReal_mono sub).trans (union_bound _ fun t =>
    s.scan.cov_concentration _ (s.pilot t) _ _ (by positivity))

/-! ### Surviving with and without the common coordinate -/

variable (q : Quality g n ε z) (C : G.Var)
  (hC : C.cov C ≤ 2) (hc : ∀ i, C.cov (s.X i) = 1)
  (start : Ax g → ℕ)

private def residual (i : Ax g × Turn g n) : G.Var :=
  s.H i - (v i.1 / T g n) • C

private def good (ε : ℝ) (x : Ax g × Turn g n → ℝ) : Prop :=
  ∀ a, survives (fun t => x (a, t) + (1 / 2 + ε) * v a) (start a) (ε - ε ^ 2)

private def survived (ε : ℝ) : Set Ω :=
  {ω | good (v := v) start ε (fun i => s.residual C i ω)}

private def shifted (ε : ℝ) : Set Ω :=
  {ω | ∀ a, survives (fun t => s.H (a, t) ω + v a / 2) (start a) (ε - ε ^ 2)}

include q in
private lemma shifted_prob : survival ε ^ (g + 1) ≤ μ.real (s.shifted start ε) := by
  let set (a) := {x : Turn g n → ℝ |
    survives (fun t => x t + v a / 2) (start a) (ε - ε ^ 2)}
  have m (a) : MeasurableSet (set a) := measurableSet_setOfPred.mpr (by fun_prop)
  have e := GSpace.orthogonal_prod (fun a t => s.H (a, t))
    (fun a b h t u => s.diag.off (fun e => h (congrArg Prod.fst e))) m
  calc
    _ = ∏ _a : Ax g, survival ε := by simp
    _ ≤ ∏ a : Ax g, μ.real {ω | (fun t => s.H (a, t) ω) ∈ set a} := by
      refine Finset.prod_le_prod₀ (fun _ _ => (survival_pos q.ε_pos q.ε_lt).le) ?_
      intro a _
      exact prob_survives (X := fun t => s.H (a, t)) (v := v a) _ _
        ⟨fun t => s.diag.self (a, t),
          fun h => s.diag.off (fun e => h (congrArg Prod.snd e))⟩
    _ = _ := e.symm

include s in
private lemma var_nonneg (a) : 0 ≤ v a :=
  (s.H (a, 0)).cov_nonneg.trans_eq (s.diag.self ..)

include q hC in
private lemma survived_prob :
    survival ε ^ (g + 1) * (1 - ε / 2) ≤ μ.real (s.survived C start ε) := by
  have := G.prob
  have sub : s.shifted start ε ⊆ s.survived C start ε ∪ {ω | B n ≤ C ω} := by
    intro ω hω
    rcases le_or_gt (B n : ℝ) (C ω) with h | h
    · exact Or.inr h
    · refine Or.inl (fun a => survives_mono (fun t => ?_) (hω a))
      change s.H (a, t) ω + _ ≤ s.H (a, t) ω - v a / T g n * C ω + _
      have h' := (div_le_iff₀ (T_pos' ..)).mpr (h.le.trans q.large)
      rw [div_mul_eq_mul_div, mul_div_assoc]
      linarith only [mul_le_mul_of_nonneg_left h' (s.var_nonneg a)]
  have tail : μ.real {ω | B n ≤ C ω} ≤ survival ε ^ (g + 1) * (ε / 2) := by
    refine le_trans ?_ q.tiny
    have h := C.tail_le (B_pos' n).le (by norm_num) hC
    rwa [show (2:ℝ) * 2 = 4 from by norm_num] at h
  rw [mul_sub, mul_one, sub_le_iff_le_add]
  exact (s.shifted_prob q start).trans ((measureReal_mono sub).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl tail)))

include hc in
private lemma survived_spike (ε z : ℝ) :
    μ.real (s.spike z ∩ s.survived C start ε) =
      μ.real (s.spike z) * μ.real (s.survived C start ε) := by
  have h (u i) : (s.X (b, u)).cov (s.residual C i) = 0 := by
    rw [residual, GSpace.Var.cov_sub_right, s.cov, GSpace.Var.cov_smul_right,
      GSpace.Var.cov_comm, hc, mul_one, sub_self]
  have mx : MeasurableSet {x : Tick g n → ℝ | ∃ u, target g n z ≤ x u} :=
    measurableSet_setOfPred.mpr (by fun_prop)
  have my : MeasurableSet {y | good (n := n) (v := v) start ε y} := by
    unfold good
    exact measurableSet_setOfPred.mpr (by fun_prop)
  exact GSpace.orthogonal _ _ h mx my

include q in
public lemma success_mass :
    signalMass g n ε z ≤ μ.real (s.success ε z start) := by
  have := G.prob
  have := win_nonempty g q.bins
  obtain ⟨D, hd, hD⟩ := s.scan.common
  let joint := s.spike z ∩ s.survived D start ε
  let bad := {ω | (∃ i, target g n z ≤ s.X i ω) ∧ B n ≤ |D ω - T g n|}
  have mass : binMass g n z * (survival ε ^ (g + 1) * (1 - ε / 2)) ≤ μ.real joint := by
    unfold joint
    rw [s.survived_spike D hd]
    exact mul_le_mul_of_nonneg (s.spike_mass z) (s.survived_prob q D hD start)
      (binMass_nonneg ..) measureReal_nonneg
  have sub : joint ⊆ s.success ε z start ∪ (bad ∪ s.pilotFail z) := by
    rintro ω ⟨hs, hr⟩
    by_cases win : wins b (fun i => s.P i ω)
    swap
    · exact Or.inr (Or.inr ⟨hs, win⟩)
    rcases le_or_gt (B n : ℝ) |D ω - T g n| with h | h
    · obtain ⟨u, hu⟩ := hs
      exact Or.inr (Or.inl ⟨⟨_, hu⟩, h⟩)
    refine Or.inl ⟨hs, win, fun a => survives_mono (fun t => ?_) (hr a)⟩
    change s.H (a, t) ω - v a / T g n * D ω + _ ≤ _
    have h' : 1 - ε ≤ D ω / T g n := by
      rw [le_div_iff₀ (T_pos' ..)]
      linarith only [(abs_lt.mp h).1, q.large]
    rw [div_mul_eq_mul_div, mul_div_assoc, drift]
    linarith only [mul_le_mul_of_nonneg_left h' (s.var_nonneg a)]
  have err : μ.real (bad ∪ s.pilotFail z) ≤
      binMass g n z * survival ε ^ (g + 1) * (ε / 2) := by
    refine (measureReal_union_le ..).trans (le_trans ?_ q.error)
    rw [add_mul, one_mul]
    exact add_le_add (s.scan.concentration D hd hD z _ (by positivity)) (s.pilot_error z)
  have le := mass.trans ((measureReal_mono sub).trans (measureReal_union_le ..))
  unfold signalMass
  linarith only [le, err]

end Signal
end OAI.NumberTheory.Langlands.Search.Wald
