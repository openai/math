module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Width
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.ThermalParameters
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Alphabet
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric

/-!
# Temperature calibration of digit-power registers; hypotheses for D2

The purely metric reading results for **one cloud** take as input a skein:
the GHZ templates in a AdmissibleGate wire system (e.g. after the auxiliary
amplification), for dimensions powers of a single digit prime. Plus the
small-permutation property. Raw temperatures; rate using step.
A number of sites is bundled in `Sites m`.

Adaptations here and in D.Sampling include
`Schanuel.ThermalSystem.Basic`, `Schanuel.Broadcast.Pattern` and `Schanuel.Compression.Readout`;
also Primitive rates per `FlagTests.Width`. Project credits apply.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet

variable {ι : Type} {m : ValuedScale ι}

structure Sites (m : ValuedScale ι) where
  length : ι → ℕ
  large : Tendsto length m.U atTop
  bound : ∃ C, ∀ i, m.step i ^ 2 * length i ≤ C
  v : ℝ
  law : Tendsto (fun i => m.step i ^ 2 * length i) m.U (𝓝 v)

lemma Sites.v_nonneg (B : Sites m) : 0 ≤ B.v :=
  ge_of_tendsto' B.law fun _ => by positivity

abbrev Sites.row (B : Sites m) (X : Type) [Finite X] [Nonempty X] : Safe m :=
  (rowReg B.length X).safe m

namespace Sites

variable (B : Sites m)

abbrev zip (X Y : Type) [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] :
    B.row X ◇ B.row Y ⇝ B.row (X × Y) :=
  AdmissibleGate.perm (X := B.row X ◇ B.row Y) (Y := B.row _) (rowZip B.length X Y)

abbrev embed {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] (e : X ≃ Y) :
    B.row X ⇝ B.row Y :=
  AdmissibleGate.perm (X := B.row X) (Y := B.row Y) (rowMap B.length e)

end Sites

namespace Sites

/-- Sites from an exact calibration identity. -/
abbrev exact (length : ι → ℕ) (v : ℝ) (hv : 0 < v)
    (h : ∀ i, m.step i ^ 2 * length i = v) : Sites m where
  length := length
  large := by
    refine tendsto_atTop.2 fun n => ?_
    have u : Tendsto (fun i => m.step i ^ 2 * (n : ℝ)) m.U (𝓝 0) := by
      simpa using (m.step_zero.pow 2).mul_const (n : ℝ)
    filter_upwards [u.eventually (ge_mem_nhds hv)] with i hi
    have l : (n : ℝ) ≤ length i :=
      (mul_le_mul_iff_right₀ (sq_pos_of_pos (m.step_pos i))).mp (hi.trans_eq (h i).symm)
    exact_mod_cast l
  bound := ⟨v, fun i => (h i).le⟩
  v := v
  law := tendsto_const_nhds.congr fun i => (h i).symm

end Sites

abbrev ThermalInput.sites (F : ThermalInput) (n : ℕ) : Sites F.C.mood :=
  .exact (pageLen F.B n) ((2 : ℝ)^n) (by positivity) fun i => by
    change F.b.step i ^ 2 * ((2 ^ n * F.B i : ℕ) : ℝ) = _
    push_cast
    rw [F.step, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_left_comm,
      inv_mul_cancel₀ (by exact_mod_cast (F.b_pos i).ne'), mul_one]

variable [Digit]

namespace Safe

/-- Digit-power dimensions; bounded rate expression (on all indices). -/
structure Neat (X : Safe m) : Prop where
  alpha (i : ι) : Alphabet (X i)
  bound : ∃ C, ∀ i, m.step i ^ 2 * Real.log (X.dim i) ≤ C

variable {X Y : Safe m}

lemma Neat.hasRate (h : X.Neat) : X.HasRate X.rate :=
  hasRate_of_bound _ (.of_forall h.bound.choose_spec)

lemma Neat.warm (h : X.Neat) (a : m.fire.Allows Digit.val) : X.Warm := by
  refine h.hasRate.warm_pow a ?_
  intro i
  rw [← Nat.card_eq_fintype_card]
  exact (h.alpha i).card

lemma Neat.of_dvd (h : X.Neat) (d : ∀ i, Fintype.card (Y i) ∣ Fintype.card (X i)) : Y.Neat := by
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨fun i => ?_, C, fun i => le_trans ?_ (hC i)⟩
  · let := h.alpha i
    apply Alphabet.of_dvd (Y := X i)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact d i
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log (Y.dim_pos i)
      (Nat.cast_le.mpr (Nat.le_of_dvd Fintype.card_pos (d i)))) (sq_nonneg _)

lemma Neat.equiv (h : X.Neat) (e : ∀ i, X i ≃ Y i) : Y.Neat :=
  h.of_dvd fun i => (Fintype.card_congr (e i)).symm.dvd

lemma Neat.fst (h : (X ◇ Y).Neat) : X.Neat :=
  h.of_dvd fun i => by
    change _ ∣ Fintype.card (X i × Y i)
    rw [Fintype.card_prod]
    exact dvd_mul_right _ _

lemma Neat.snd (h : (X ◇ Y).Neat) : Y.Neat :=
  (h.equiv (Y := Y ◇ X) (fun _ => Equiv.prodComm ..)).fst

lemma Neat.pair (h : X.Neat) (k : Y.Neat) : (X ◇ Y).Neat := by
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨d, hd⟩ := k.bound
  refine ⟨fun i => ?_, c+d, fun i => ?_⟩
  · let := h.alpha i
    let := k.alpha i
    exact inferInstanceAs (Alphabet (X i × Y i))
  · rw [show (X ◇ Y).dim i = _ from Frame.dim_prod X.toFrame Y.toFrame i,
      Real.log_mul (X.dim_pos i).ne' (Y.dim_pos i).ne', mul_add]
    exact add_le_add (hc i) (hd i)

lemma neat_unit : (unitR : Safe m).Neat :=
  ⟨fun _ => inferInstanceAs (Alphabet Unit), 0, fun i => by
    rw [Frame.dim, show Fintype.card ((unitR : Safe m) i) = 1 from Fintype.card_unique (α := Unit)]
    simp⟩

end Safe

namespace Sites

variable (B : Sites m)

omit [Digit] in
lemma hasRate_row (X : Type) [Finite X] [Nonempty X] :
    (B.row X).HasRate (B.v * width X) :=
  Safe.hasRate_pow (card_rowReg B.length X) B.law

lemma neat_row (X : Type) [Alphabet X] : (B.row X).Neat := by
  obtain ⟨C, hC⟩ := B.bound
  refine ⟨fun i => inferInstanceAs (Alphabet (Fin (B.length i) → X)), C*width X, fun i => ?_⟩
  rw [Frame.dim, show Fintype.card (B.row X i) = _ from card_rowReg B.length X i, Nat.cast_pow,
    Real.log_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC i) (width_nonneg X)

end Sites

/-- Thermal assumptions on one cloud. -/
structure TemperatureCalibration (W : Safe m → Type*) [Wires W] [∀ X, MetricSpace (W X)] [IsometricGates W] [Nice W] where
  heat (X : Safe m) (b t : ℝ) : W X
  dist_heat {X : Safe m} (hx : X.Neat) {b t t' : ℝ} (ht : b ≤ t) (ht' : b ≤ t') :
    dist (heat X b t) (heat X b t') ^ 2 = X.rate / 2 * (t-t')^2
  run_heat {X Y : Safe m} (hx : X.Neat) (e : ∀ i, X i ≃ Y i) {b t : ℝ} (ht : b ≤ t) :
    run (AdmissibleGate.perm e) (heat X b t) = heat Y b t
  pack_heat {X Y : Safe m} (hx : X.Neat) (hy : Y.Neat) {b t : ℝ} (ht : b ≤ t) :
    heat X b t ⊠ heat Y b t = heat (X ◇ Y) b t

  ctrl_heat {X Y : Safe m} (hx : X.Neat) (hy : Y.Neat) (f : ∀ i, X i → Equiv.Perm (Y i))
      {b l t : ℝ} (hl : b ≤ l) (ht : l ≤ t) :
    run (AdmissibleGate.perm (fun i => byKey (f i))) (heat X b t ⊠ heat Y b l) = heat X b t ⊠ heat Y b l
  perm_small {X : Safe m} (e : ∀ i, Equiv.Perm (X i))
      (h : Tendsto (fun i => (Nat.card {x // e i x ≠ x} : ℝ) / X.dim i) m.U (𝓝 0))
      (x : W X) : run (AdmissibleGate.perm e) x = x

end OAI.NumberTheory.Transcendence.PeriodBounds
