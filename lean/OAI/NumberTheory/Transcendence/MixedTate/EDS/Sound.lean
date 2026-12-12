module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Inputs
public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Stuffle
public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Regularize
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PolylogDeriv
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Series
import Mathlib.Analysis.Complex.AbelLimit
import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.KZPath

/-!
# Soundness by finite sums and Abel limits

We deduce the EDS relations one at a time by comparing finite multiple
harmonic sums up to an additive error tending to zero (even when divergent
sums appear). We then pass to tangential regularized Abel limits using
Hoffman associator technology already available.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS

open Curves

namespace Analysis

open Filter Topology Finset Hoffman SeriesProof

def S (u : List ℕ) (n : ℕ) : ℝ := partialValue (index u).get n
def ζ (u : List ℕ) : ℝ := mzv (index u)

@[simp] lemma S_nil (n) : S [] n = 1 := partialValue_empty _ _
@[simp] lemma S_zero (i u) : S (i::u) 0 = 0 := by rw [S, index_cons, partial_append_zero]

def r (i n : ℕ) : ℝ := ((n+1)^(i+1))⁻¹

lemma S_succ (i u n) : S (i::u) (n+1) = S (i::u) n + r i n * S u n := by
  rw [add_comm (S _ _), ← sub_eq_iff_eq_add]
  unfold S
  rw [index_cons, partial_append_diff, div_eq_inv_mul]; rfl

lemma S_nonneg (u n) : 0 ≤ S u n := by unfold S partialValue; positivity

lemma S_mono (u) : Monotone (S u) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases u with _|⟨i,u⟩
  · simp
  rw [S_succ]; exact le_add_of_nonneg_right (mul_nonneg (by unfold r; positivity) (S_nonneg ..))

lemma S_ss (u v n) : ss (fun w => S w n) u v = S u n * S v n := by
  induction n generalizing u v with
  | zero =>
    rcases u with _|⟨i,u⟩
    · simp
    rw [S_zero, zero_mul]
    refine ss_zero _ ?_
    rintro (_|⟨j,w⟩) hw
    · exact (stuffle_ne_nil (by simp) hw rfl).elim
    · simp
  | succ n ih =>
    rcases u with _|⟨i,u⟩
    · simp
    rcases v with _|⟨j,v⟩
    · simp
    have h := ih (i::u) (j::v)
    rw [ss_cons] at h ⊢
    have e : r (i+j+1) n = r i n * r j n := by
      unfold r
      rw [show i+j+1+1 = (i+1)+(j+1) by omega, pow_add, mul_inv]
    simp only [S_succ, ss_add, ss_mul_left, ih, e]
    linear_combination h

lemma tendsto_S {u} (h : Conv u) : Tendsto (S u) atTop (𝓝 (ζ u)) :=
  (((admissible_index _).2 h).hasSum.summable.hasSum).comp (tendsto_box _)

lemma tends_error (u) {v} (hv : Conv v) :
    Tendsto (fun n => S u n * (ζ v - S v n)) atTop (𝓝 0) := by
  rcases v with _|⟨i,v⟩
  · simp [ζ]
  let T (n) := ss (fun w => S (i::w) n) u v
  let L := ss (fun w => ζ (i::w)) u v
  have hT : Tendsto T atTop (𝓝 L) := by
    dsimp only [T, L, ss]
    induction stuffle u v with
    | nil => simp
    | cons w l ih => exact (tendsto_S (by simpa using hv : Conv (i::w))).add ih
  have step (n) : T (n+1) = T n + S u n * (S (i::v) (n+1) - S (i::v) n) := by
    simp only [T, S_succ, ss_add, ss_mul_left, S_ss]; ring
  have bound (n k : ℕ) (hk : n ≤ k) :
      S u n * (S (i::v) k - S (i::v) n) ≤ T k - T n := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [step]
      have := mul_le_mul_of_nonneg_right (S_mono u hk) (sub_nonneg.mpr
        (S_mono (i::v) (Nat.le_succ k)))
      rw [← sub_add_sub_cancel (S (i::v) (k+1)) (S (i::v) k), mul_add]
      exact (add_le_add this ih).trans (le_of_eq (by ring))
  have hT' : Tendsto (fun n => L - T n) atTop (𝓝 0) := by simpa using hT.const_sub L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT' (fun n => ?_) (fun n => ?_)
  · exact mul_nonneg (S_nonneg ..) (sub_nonneg.mpr <|
      ge_of_tendsto (tendsto_S hv) ((eventually_ge_atTop n).mono (fun _ h => S_mono _ h)))
  · exact le_of_tendsto_of_tendsto (((tendsto_S hv).sub_const _).const_mul _)
      (hT.sub_const _) ((eventually_ge_atTop n).mono (fun k hk => bound n k hk))

/-- Regularized limit of a sequence via Abel summation. -/
def Abel (s : ℕ → ℝ) (z : ℂ) : Prop :=
  ∃ (a : ℕ → ℝ) (F : ℝ → ℝ),
    (∀ n, ∑ i ∈ range (n+1), a i = s n) ∧
    (∀ t ∈ Set.Ioo (0:ℝ) 1, HasSum (fun n => a n * t^n) (F t)) ∧
    RegAt (fun t => F t) z

namespace Abel

variable {s s' : ℕ → ℝ} {z z' : ℂ}

lemma add (h : Abel s z) (h' : Abel s' z') : Abel (fun n => s n + s' n) (z+z') := by
  obtain ⟨a,F,ha,hF,hr⟩ := h
  obtain ⟨b,G,hb,hG,hr'⟩ := h'
  refine ⟨a+b, F+G, by simp [sum_add_distrib, ha, hb], fun t ht => ?_, ?_⟩
  · simpa [add_mul] using (hF t ht).add (hG t ht)
  · simpa [Pi.add_def] using hr.add hr'

lemma mul (h : Abel s z) (c : ℝ) : Abel (fun n => c * s n) (c*z) := by
  obtain ⟨a,F,ha,hF,hr⟩ := h
  refine ⟨fun n => c*a n, fun t => c*F t, by simp [← mul_sum, ha], fun t ht => ?_, ?_⟩
  · simpa [mul_assoc] using (hF t ht).mul_left c
  · simpa using hr.const_mul c

lemma limit (h : Abel s z) {r : ℝ} (hr : Tendsto s atTop (𝓝 r)) : z = r := by
  obtain ⟨a,F,ha,hF,hz⟩ := h
  have ht : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 r) :=
    (tendsto_add_atTop_iff_nat 1).1 (by simpa [ha])
  exact hz.unique ((RegAt.of_tendsto (Real.tendsto_tsum_powerSeries_nhdsWithin_lt ht).ofReal).congr
    (fun t ht => congrArg _ (hF t ht).tsum_eq))

lemma zero : Abel (fun _ => 0) 0 :=
  ⟨fun _ => 0, fun _ => 0, by simp, by simp, by
    simpa using RegAt.of_tendsto (tendsto_const_nhds (x := (0 : ℂ)))⟩

end Abel

open Confluence

lemma code_index (u) : code (index u) = spell u := by
  induction u <;> simp [code_append, code_singleton, *]

lemma f_aux_scale (t : ℝ) (w : List Bool) (n) :
    f t (w.map aux) n = f 1 (w.map aux) n * t^n := by
  induction w generalizing n with
  | nil => cases n <;> simp
  | cons a w ih =>
    cases a
    · rw [List.map_cons, aux, f_X, f_X, ih]; ring
    · rw [List.map_cons, aux, f_cons (by simp), f_cons (by simp)]
      rw [div_mul_eq_mul_div, neg_mul, sum_mul]
      congr 2
      apply sum_congr rfl
      intro i hi
      rw [ih]
      simp only [Confluence.r, reduceCtorEq, ↓reduceIte, one_pow, one_mul]
      rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (mem_range.1 hi).le]

def signed (A : Words ℂ Bool) (w : List Bool) : ℂ :=
  (-1)^w.count true * A w

variable {A : Words ℂ Bool} (ha : IsKZ A)
include ha

lemma abel (u) : Abel (S u) (signed A (spell u)) := by
  let w := (spell u).map aux
  have hl := legal_aux (end_spell u)
  have h : Abel (fun n => (-1)^(index u).length * S u n) (A (spell u)) := by
    refine ⟨f 1 w, G w, ?_, ?_, ha.reg_aux (end_spell u)⟩
    · intro n
      unfold w S
      rw [← code_index, partial_identity _ (index_pos u)]
    intro t ht
    rw [show (fun n => f 1 w n * t^n) = f t w from funext fun n => (f_aux_scale ..).symm]
    exact (hl.summable (.inl ⟨ht.1.le, ht.2⟩)).hasSum
  have hc : (spell u).count true = (index u).length := by rw [← code_index, code_count_true]
  simpa [signed, hc, ← mul_assoc, ← mul_pow] using h.mul ((-1)^(index u).length)

lemma signed_ss (u) {v} (hv : Conv v) :
    signed A (spell u) * signed A (spell v) = ss (fun w => signed A (spell w)) u v := by
  rw [(abel ha v).limit (tendsto_S hv), mul_comm, ← sub_eq_zero]
  have h : Abel (fun n => S u n * S v n) (ss (fun w => signed A (spell w)) u v) := by
    simp only [← S_ss, ss]
    induction stuffle u v with
    | nil => simpa using Abel.zero
    | cons w l ih => simpa using (abel ha w).add ih
  have he := ((abel ha u).mul (ζ v)).add (h.mul (-1))
  rw [show (fun n => ζ v * S u n + -1 * (S u n * S v n)) =
    fun n => S u n * (ζ v - S v n) by ext; ring] at he
  simpa [sub_eq_add_neg] using he.limit (tends_error u hv)

lemma signed_shuffle (u v) :
    shuffleSum (signed A) u v = signed A u * signed A v := by
  unfold signed
  rw [mul_mul_mul_comm, ← pow_add, ← ha.shuffle, ← shuffleSum_mul_left]
  apply shuffleSum_congr
  intro w hw
  rw [(perm_of_mem_shuffles hw).count_eq, List.count_append]

variable (K : Type) [Field K] [Algebra K ℂ]

/-- Associator with signs converted, on the shuffle algebra. -/
def evalAll (h : IsKZ A) : H K →ₐ[K] ℂ :=
  AlgHom.ofLinearMap (H.lift (signed A))
    (by rw [← word_nil, H.lift_word]; simp [signed, h.nil])
    (by
      intro P Q
      induction P using H.induction_word with
      | word u =>
        induction Q using H.induction_word with
        | word v => simp [H.word_mul, map_shuffleSum, signed_shuffle h]
        | _ => simp [mul_add, *]
      | _ => simp [add_mul, *])

def evalOne (h : IsKZ A) := (evalAll K h).comp (H1 K).val

lemma evalOne_Y (u) : evalOne K ha (Y K u) = signed A (spell u) :=
  H.lift_word _ _

lemma soundAt : SoundAt K := by
  have : CharZero K := CharZero.of_module ℂ
  let z := (evalOne K ha).comp (forget K)
  have ez : Evaluates z := fun i =>
    (evalOne_Y ha K i.val).trans ((abel ha i.val).limit (tendsto_S i.prop))
  have unique (g : H0 K →ₐ[K] ℂ) (eg : Evaluates g) : g = z :=
    AlgHom.toLinearMap_injective (Z_ext (fun i => (eg i).trans (ez i).symm))
  refine ⟨⟨(ySlice K).equiv, Slice.equiv_X _, Slice.equiv_C _⟩, reg_unique K,
    ⟨z, ez, unique⟩, ?_⟩
  intro reg hr g eg u v
  rw [unique g eg]
  have : z.comp reg = evalOne K ha := by
    apply (ySlice K).ext
    · rw [AlgHom.comp_apply, hr.1, map_zero, ← Y_zero, evalOne_Y]
      simp [signed, ha.letter]
    · intro c
      rw [AlgHom.comp_apply, hr.2]
      rfl
  change z.comp reg (_ - ss (Y K) u v.val) = 0
  rw [this, map_sub, map_mul, map_ss, sub_eq_zero]
  simp only [evalOne_Y]
  exact signed_ss ha u v.property

end Analysis

theorem sound : Sound :=
  fun K _ _ => Analysis.soundAt Hoffman.associator_kz K

end OAI.NumberTheory.Transcendence.MixedTate.EDS
