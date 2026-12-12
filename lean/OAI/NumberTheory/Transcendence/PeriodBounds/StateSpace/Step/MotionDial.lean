module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Dial
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Realify
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionSlide
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tick

/-!
# Dial laws from the linear action (compare FullBand.Dial)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace DialAux

open Matrix

lemma dialMatrix_tick [Digit] (ι : Type) [DecidableEq ι] (k : ℤ) :
    dialMatrix ι (Real.log (tick k)) = tickDiag (fun _ => k) := by
  ext; simp [dialMatrix_eq, Real.exp_log (tick_pos _), tickDiag, one_apply, diagonal_apply]

lemma dialMatrix_add (ι : Type) [Fintype ι] (s r : ℝ) :
    dialMatrix ι (s+r) = dialMatrix ι s * dialMatrix ι r := by
  simp [dialMatrix, Real.exp_add, ← mul_smul, mul_comm]

lemma dialMatrix_reindex {ι κ : Type} (s : ℝ) (e : ι ≃ κ) :
    dialMatrix κ s = Matrix.reindex e e (dialMatrix ι s) := by
  classical
  ext; simp [dialMatrix_eq, one_apply]

lemma dialMatrix_append (ι κ : Type) (s : ℝ) :
    dialMatrix (ι ⊕ κ) s = fromBlocks (dialMatrix ι s) 0 0 (dialMatrix κ s) := by
  classical
  ext (_|_) (_|_) <;> simp [dialMatrix_eq, one_apply]

lemma dialMatrix_pile (ι κ : Type) [DecidableEq κ] (s : ℝ) :
    dialMatrix (κ × ι) s =
      (blockDiagonal (fun _ => dialMatrix ι s)).submatrix Prod.swap Prod.swap := by
  classical
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j <;> simp [dialMatrix_eq, blockDiagonal_apply, one_apply, h]

lemma dialMatrix_moderate (ι : Type) [Fintype ι] [DecidableEq ι]
    {K s : ℝ} (h : |s| ≤ K) :
    Moderate K (dialMatrix ι s) := by
  have f (r) (hr : r ≤ K) (i j : ι) : ‖dialMatrix ι r i j‖ ≤ Real.exp K := by
    by_cases e : i = j
    · simpa [dialMatrix_eq, e] using hr
    · simp [dialMatrix_eq, one_apply, e, (Real.exp_pos _).le]
  refine ⟨dialMatrix_det_ne _ _, f s ((le_abs_self _).trans h), ?_⟩
  have inv : (dialMatrix ι s)⁻¹ = dialMatrix ι (-s) :=
    inv_eq_right_inv (by rw [← dialMatrix_add]; simp [dialMatrix_eq])
  rw [inv]
  exact f _ ((neg_le_abs _).trans h)

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

section
variable [ActLaw]

lemma dial_zero (x : StateSpace A t ι) : x.dial 0 = x := by
  classical
  let := Fintype.ofFinite ι
  rw [dial, dialMatrix_eq, Real.exp_zero, one_smul, act_one]

lemma dial_add (s r : ℝ) (x : StateSpace A t ι) : x.dial (s+r) = (x.dial r).dial s := by
  classical
  let := Fintype.ofFinite ι
  rw [dial, dialMatrix_add]
  exact act_mul (dialMatrix_det_ne _ _) (dialMatrix_det_ne _ _) x

lemma isometry_dial (s : ℝ) : Isometry (dial s : StateSpace A t ι → _) := by
  classical
  let := Fintype.ofFinite ι
  exact isometry_act (dialMatrix_det_ne _ _)

lemma wMap_dial (s : ℝ) : WMap (dial s : StateSpace A t ι → _) := by
  classical
  let := Fintype.ofFinite ι
  exact wMap_act (dialMatrix_det_ne _ _)

lemma continuous_dial :
    Continuous (fun p : ℝ × StateSpace A t ι => p.2.dial p.1) := by
  classical
  let := Fintype.ofFinite ι
  rw [continuous_iff_continuousAt]
  intro p
  have e : (fun q : ℝ × StateSpace A t ι => q.2.dial q.1) =
      Function.uncurry act ∘ (fun q => (dialMatrix ι q.1, q.2)) := funext fun _ => rfl
  rw [e]
  exact (continuousAt_act _ (by exact dialMatrix_det_ne _ _)).comp
    (by unfold dialMatrix; fun_prop)

lemma localized_dial (s : ℝ) {x : StateSpace A t ι} (hx : x.Localized) :
    (x.dial s).Localized := by
  classical
  let := Fintype.ofFinite ι
  exact localized_act hx (dialMatrix_det_ne _ _)

lemma length_dial (s : ℝ) {x : StateSpace A t ι} (hx : x.Localized) :
    (x.dial s).length = x.length - Nat.card ι * t.width * s := by
  classical
  let := Fintype.ofFinite ι
  rw [dial, length_act hx (dialMatrix_det_ne _ _), det_dialMatrix,
    Real.norm_of_nonneg (by positivity), Real.log_pow, Real.log_exp,
    Nat.card_eq_fintype_card]
  ring
end

section
variable [ActBlockLaw]

lemma dial_tensor {κ : Type} [Finite κ] (s : ℝ) (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).dial s = (x.dial s).tensor (y.dial s) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [dial, dialMatrix_append]
  exact act_tensor (dialMatrix_det_ne _ _) (dialMatrix_det_ne _ _) x y

lemma dial_reindex {κ : Type} [Finite κ] (s : ℝ) (e : ι ≃ κ) (x : StateSpace A t ι) :
    (x.reindex e).dial s = (x.dial s).reindex e := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [dial, dialMatrix_reindex _ e]
  exact act_reindex (dialMatrix_det_ne _ _) e x

lemma dial_pile {κ : Type} [Finite κ] (s : ℝ) (x : κ → StateSpace A t ι) :
    (pile x).dial s = pile (fun i => (x i).dial s) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [dial, dialMatrix_pile]
  exact act_pile (fun _ => dialMatrix_det_ne _ _) x
end

omit [A.FlagInterpolation] [A.Fold] in
lemma slide_split (c d : ι → ℤ) {B : DigitBand ι} {s : Tail} {δ : ℝ} {x : A (Labels B)}
    (h : (B.cut d).Splits t s x δ) :
    ((B.shift c).cut (d+c)).Splits t s (run (B.slide c).toEquiv x) δ := by
  have f := DigitBand.Parts.along_splice (A := A) c (B.cut d)
    ((B.shift c).cut (d+c)) rfl (B.low_shift c d) (B.high_shift c d)
  change DigitBand.Parts.Splits _ _ _ (run (DigitBand.along c rfl) x) _
  cases s
  · obtain ⟨y,r⟩ := h
    use run (DigitBand.along c (B.high_shift c d)) y
    specialize f (A.anchor _ t.l) y
    rw [A.run_anchor] at f
    rw [← f, dist_run]; exact r
  · obtain ⟨y,r⟩ := h
    use run (DigitBand.along c (B.low_shift c d)) y
    specialize f y (A.anchor _ t.u)
    rw [A.run_anchor] at f
    rw [← f, dist_run]; exact r

variable [TickFacts]

lemma tails_tick {a : Bond} {s : Tail} {j : ℤ} {x : StateSpace A t ι} (hx : x.Tails a s j)
      (k : ℤ) :
    (x.dial (Real.log (tick k))).Tails a s (j+k) := by
  classical
  let := Fintype.ofFinite ι
  let c : ι → ℤ := fun _ => k
  intro C
  rw [← C.shift_neg c]
  intro i hi
  rw [dial, dialMatrix_tick, tickDiag, TickFacts.restrict_ticks]
  rw [show s.cut (j+k) i = s.cut j i + k by cases s <;> simp [Tail.cut] <;> omega]
  exact slide_split c (fun _ => s.cut j i) (hx _ i hi)

end DialAux

theorem DialLaw.of_prerequisites [ActLaw] [ActBlockLaw] [TickFacts] : DialLaw where
  dial_zero := DialAux.dial_zero
  dial_add := DialAux.dial_add
  isometry_dial := DialAux.isometry_dial
  wMap_dial := DialAux.wMap_dial
  continuous_dial := DialAux.continuous_dial
  localized_dial := DialAux.localized_dial
  length_dial := DialAux.length_dial
  dial_tensor := DialAux.dial_tensor
  dial_reindex := DialAux.dial_reindex
  dial_pile := DialAux.dial_pile
  tails_tick := DialAux.tails_tick

theorem DialCloseLaw.of_prerequisites [ModerateLaw] : DialCloseLaw where
  dial_close := by
    intro _ ι _ w a K
    classical
    let := Fintype.ofFinite ι
    obtain ⟨b,h⟩ := act_close (ι := ι) w a K
    exact ⟨b, fun hw _ _ hx _ hs => h hw hx (DialAux.dialMatrix_moderate _ hs)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
