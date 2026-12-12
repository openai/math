module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Dilution
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.GateEvaluation
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace

/-!
# Cost after sequential dilution

Credits as in `Ration`. In particular adapts the analogous
centered-geometry calculations in `PeriodBounds.Current.Anneal` (Register),
all credits there without limitation (see also Grain/Porridge).
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.BlockFormula

open OAI.NumberTheory.Transcendence.Schanuel CAT Presentation Circuit PeriodBounds Equiv Filter
open scoped unitInterval

variable {ι : Type} {G : Reg ι → Type} {X A : Reg ι} {d : EvaluationScale ι} {m : ℕ}

lemma seats_div (h : DivPow A X) (n : ℕ) : DivPow (seats A n) X := by
  induction n with
  | zero => exact h
  | succ _ ih => exact h.prod ih

lemma seats_crew (h : d.crew m A) (n : ℕ) : d.crew ((n+1)*m) (seats A n) := by
  induction n with
  | zero => simpa [seats] using h
  | succ n ih =>
    rw [add_comm _ 1, add_mul, one_mul]
    exact h.pair ih

lemma table_stage {b : Cable (X.prod A)} (h : d.Stage m b) (n : ℕ) :
    d.Stage (m+n*m+2) (table b n) := by
  cases n with
  | zero => exact h.mono (by omega)
  | succ n => exact (h.tensor (.O (seats_crew h.crew.snd n))).perm _

lemma stack_depth (n : ℕ) : (stack (ι := ι) n).depth = n := by
  induction n <;> simp [stack, *]

lemma dilutePair_depth (p : Bool → Script G (X.prod A)) (n : ℕ) :
    (dilutePair p n).depth = n := by rw [dilutePair, Rope.depth_map, stack_depth]

lemma dilutePair_bound {p : Bool → Script G (X.prod A)} {l : List (Σ X, G X)}
    (h : ∀ s, (p s).depth ≤ m ∧ (p s).gates ⊆ l) (n : ℕ) :
    (dilutePair p n).All fun a => ∀ s, (a s).depth ≤ m+3 ∧ (a s).gates ⊆ l := by
  rw [dilutePair, Rope.all_map]
  apply Rope.All.of_true
  intro j s
  obtain ⟨d,g⟩ := h s
  cases n with
  | zero => exact ⟨d.trans (by omega), g⟩
  | succ n => simpa [place] using h s

variable [OperatorBounds] {C : PriceSystem ι}

private lemma occupy_exchange (y : Hall C (A.safe C.mood)) (n : ℕ) :
    run (AdmissibleGate.perm (exchange A n)) (occupy y (n+1) 0) =
      hallO C (A.safe _) ⊠ occupy y n 0 := by
  cases n with
  | zero =>
    simp only [occupy, Fin.cases_zero]
    exact run_swap ..
  | succ n =>
    simp only [occupy, Fin.cases_zero]
    simp only [seats]
    rw [Hall.hallO_pair]
    state_circuit
    hatch!
    intros; rfl

open AdmissibleGate.PermTrace

lemma occupy_send (y : Hall C (A.safe C.mood)) (n : ℕ) (j : Fin (n+1)) :
    run (AdmissibleGate.perm (send A n j)) (occupy y n 0) = occupy y n j := by
  induction n with
  | zero =>
    rw [send, ← perm_idG, run_id]
    rfl
  | succ n ih =>
    rw [send]
    induction j using Fin.cases with
    | zero => rw [Fin.cases_zero, ← perm_idG, run_id]
    | succ j =>
      rw [Fin.cases_succ, ← perm_seq, run_seq, occupy_exchange, ← perm_par, run_par,
          ← perm_idG, run_id, ih]
      simp only [occupy, Fin.cases_succ]

variable {p : Bool → Script G (X.prod A)} {b : Cable (X.prod A)}
  {x : Hall C (X.safe C.mood)} {y : Hall C (A.safe C.mood)}
  {τ : Program C.mood G}

theorem terminal_place (h : EvaluationDiagram.terminal C τ b p = x ⊠ y)
    (n : ℕ) (j : Fin (n+1)) :
    EvaluationDiagram.terminal C τ (table b n) (fun s => place (p s) n j) = x ⊠ occupy y n j := by
  cases n with
  | zero => exact h
  | succ n =>
    -- As in Play on general BlockStates; here only on a leaf.
    simp only [EvaluationDiagram.terminal, endpoint, place, table, Cable.eval,
      Script.play_seq, Script.play_perm] at h ⊢
    conv_lhs =>
      enter [2]
      erw [Script.play_reindex]
    erw [Script.play_reindex]
    simp only [Script.play_tensor, Script.play_ident]
    rw [← (isometry_run _).map_chord, ← (isometry_run _).map_chord,
      chord_pack', chord_same, h]
    rw [← perm_assocG, run_assoc, ← perm_par, run_par, ← perm_idG, run_id]
    rw [← occupy_send y _ j]
    rfl

/-! ArithmeticOrbits calculation: cf. especially Anneal (Register). -/

variable (y)

lemma column_O (A : Reg ι) (n : ℕ) :
    column (hallO C (A.safe _)) n = hallO C _ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [column, ih, ← Hall.hallO_pair]; rfl

private lemma adding_column (n : ℕ) (t : I) :
    chord (column y n) (hallO C _) t = column (chord y (hallO C _) t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [column, ← column_O A (n+1), column, chord_pack', column_O, ih, column]

lemma mean (n : ℕ) :
    (stack n).read C.U (occupy y n) = column (chord (hallO C _) y (part n)) n := by
  let c := hallO C (A.safe _)
  induction n with
  | zero =>
    rw [column, show part 0 = 1 by ext; simp [part], chord_one]
    rfl
  | succ n ih =>
    have fr : chord (chord c y (part n)) c (part (n+1)) = chord c y (part (n+1)) := by
      have h := chord_convexComb c y (part n) 0 (part (n+1))
      rw [chord_zero] at h
      rw [← h]
      congr 1
      ext
      simp [Set.Icc.coe_convexComb, part]
      field_simp
      ring
    rw [stack, Rope.read, Rope.read_map, (stack n).read_eq _ (fun z => c ⊠ z)
      (pack_chord_left _) (f := occupy y n), ih, Rope.read, tendsto_const_nhds.limUnder_eq]
    · simp only [occupy, Fin.cases_zero]
      rw [chord_pack', adding_column, fr, column.eq_2]
    · apply Rope.All.of_true
      simp [occupy, c]

variable {y}

theorem play_dilutePair (h : EvaluationDiagram.terminal C τ b p = x ⊠ y) (n : ℕ) :
    (dilutePair p n).play C τ (table b n) =
      x ⊠ column (chord (hallO C _) y (part n)) n := by
  rw [EvaluationDiagram.play, dilutePair, Rope.read_map, ← mean]
  apply Rope.read_eq _ _ _ (pack_chord_left x)
  exact .of_true fun j => terminal_place h n j

private lemma sq_column (h : Circuit.Balanced (hallO C _) y) (n : ℕ) :
    dist (column y n) (hallO C _) ^ 2 =
      (n+1:ℝ) * dist y (hallO C _) ^ 2 := by
  induction n with
  | zero => simp [column, seats]
  | succ n ih =>
    rw [column, ← column_O A (n+1), column, h.symm.sq_pack_left, column_O, ih, Nat.cast_succ]
    ring

-- Factored out of bound_dilutePair for reuse in §8.6.
lemma column_dilution (g : Circuit.Balanced (hallO C _) y) (n : ℕ) :
    dist (column (chord (hallO C _) y (part n)) n) (hallO C _) =
      dist y (hallO C _) / √(n+1:ℝ) := by
  have hc := (Circuit.Balanced.refl (hallO C _)).chord g (part n)
  rw [chord_same] at hc
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [sq_column hc, dist_chord_left, div_pow, Real.sq_sqrt (by positivity), dist_comm y]
  dsimp [part]
  field_simp

theorem bound_dilutePair (h : EvaluationDiagram.terminal C τ b p = x ⊠ y) (g : Circuit.Balanced (hallO C _) y)
    (n : ℕ) :
    dist ((dilutePair p n).play C τ (table b n)) (x ⊠ hallO C _) =
      dist y (hallO C _) / √(n+1:ℝ) := by
  rw [play_dilutePair h, dist_pack_left, column_dilution g]

end OAI.NumberTheory.Transcendence.VolumeComparison.BlockFormula
