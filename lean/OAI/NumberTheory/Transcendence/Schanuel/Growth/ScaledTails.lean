module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.TailBounds
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.TailFlow
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.TailGrading

/-!
# Displacement estimates in the rescaled space

A binary equivalence relation on raw sequences: normalized L² tails
of the move are uniformly small (along the ultrafilter) beyond a
sufficiently large normalized strike.

Non-locally-compact case: even among sequences at bounded normalized
distance not everyone is financed. Financed implies distance bounded;
on anchors we have equivalence.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

open Filter
open scoped Alphabet NNReal

namespace StateSpace

variable {A : StateSpace} [A.Buffered] {X Q K : Type}

lemma tailNorm_shift_shift (x y : A X) (t s : ℝ) :
    tailNorm (A.shift x t) (A.shift y t) s = tailNorm x y s :=
  letI := A.alphabet x
  (A.anchorLine X).tailNorm_shift_shift (A.parallel x) (A.parallel y) _ _

lemma tailNorm_raise (x y : A (Q × K)) (t : ℝ≥0) (s : ℝ) :
    tailNorm (raise t x) (raise t y) s ≤ tailNorm x y s :=
  letI := A.alphabet x
  Ray.tailNorm_flow_le ..

end StateSpace
namespace Growth.StateFamily

variable {ι : Type*} {B : ScaledFamily ι} [∀ i, (B.arena i).Buffered] {X Y Q K : ι → Type}
local notation "ρ" i:max => √(B.weight i)

def UniformTail (x y : StateFamily B X) : Prop :=
  ∀ ε > (0 : ℝ), ∃ R : ℝ, 0 ≤ R ∧
    ∀ᶠ i in B.U, ρ i * tailNorm (x i) (y i) (R / ρ i) ≤ ε

variable {x y z w : StateFamily B X}

lemma UniformTail.of_le {z w : StateFamily B Y} (h : UniformTail x y)
    (g : ∀ᶠ i in B.U, ∀ s, tailNorm (z i) (w i) s ≤ tailNorm (x i) (y i) s) : UniformTail z w := by
  intro ε hε
  obtain ⟨R, hR, b⟩ := h ε hε
  exact ⟨R, hR, (b.and g).mono fun i hi =>
    (mul_le_mul_of_nonneg_left (hi.2 _) (Real.sqrt_nonneg _)).trans hi.1⟩

@[refl, simp] lemma UniformTail.refl (x : StateFamily B X) : UniformTail x x :=
  fun _ hε => ⟨0, le_rfl, Eventually.of_forall fun _ => by rw [tailNorm_self, mul_zero]; exact hε.le⟩

@[symm] lemma UniformTail.symm (h : UniformTail x y) : UniformTail y x :=
  h.of_le (Eventually.of_forall fun _ _ => (tailNorm_comm ..).le)

@[trans] lemma UniformTail.trans (h : UniformTail x y) (g : UniformTail y z) : UniformTail x z := by
  intro ε hε
  obtain ⟨R, hR, b⟩ := h (ε/2) (half_pos hε)
  obtain ⟨S, hS, c⟩ := g (ε/2) (half_pos hε)
  refine ⟨R + S, add_nonneg hR hS, (b.and c).mono ?_⟩
  rintro i ⟨b', c'⟩
  rw [add_div]
  refine (mul_le_mul_of_nonneg_left
    (tailNorm_triangle _ (y i) _ (by positivity) (by positivity)) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add]
  exact (add_le_add b' c').trans_eq (add_halves _)

/-- Eventual strikes formulation. -/
lemma UniformTail.eventually (h : UniformTail x y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ i in B.U, ρ i * tailNorm (x i) (y i) (R / ρ i) ≤ ε := by
  obtain ⟨r, -, b⟩ := h ε hε
  refine (eventually_ge_atTop r).mono fun R hR => b.mono fun i hi =>
    (mul_le_mul_of_nonneg_left (tailNorm_antitone _ _
      (div_le_div_of_nonneg_right hR (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)).trans hi

lemma UniformTail.dist_bounded (h : UniformTail x y) :
    ∃ C : ℝ, ∀ᶠ i in B.U, ρ i * dist (x i) (y i) ≤ C := by
  obtain ⟨R, hR, b⟩ := h 1 zero_lt_one
  refine ⟨1 + R, b.mono fun i hi => ?_⟩
  rcases (Real.sqrt_nonneg (B.weight i)).eq_or_lt with e | e
  · rw [← e, zero_mul]; positivity
  refine (mul_le_mul_of_nonneg_left (dist_le_tailNorm _ _
    (div_nonneg hR e.le)) e.le).trans ?_
  rw [mul_add, mul_div_cancel₀ _ e.ne']
  gcongr

lemma UniformTail.sq_finite (h : UniformTail x y) :
    ∃ C : ℝ, sq x y ≤ algebraMap ℝ _ C := by
  obtain ⟨C, b⟩ := h.dist_bounded
  refine ⟨C^2, ?_⟩
  rw [sq, Scale.eval, ← trim_const]
  refine trim_mono (b.mono fun i hi => ?_)
  simpa only [mul_pow, Real.sq_sqrt (B.nonneg i)] using
    pow_le_pow_left₀ (by positivity) hi 2

omit [∀ i, (B.arena i).Buffered] in
private lemma move_small {ε : ℝ} (hε : 0 < ε)
    (h : sq x y ≤ algebraMap ℝ _ (ε^2 / 2)) :
    ∀ᶠ i in B.U, ρ i * dist (x i) (y i) ≤ ε := by
  rw [sq, Scale.eval, ← trim_const] at h
  refine (trim_le_iff.mp h (ε^2 / 2) (by positivity)).mono fun i hi =>
    le_of_sq_le_sq ?_ hε.le
  rw [mul_pow, Real.sq_sqrt (B.nonneg i)]
  exact hi.le.trans_eq (add_halves _)

lemma finance_of_sq_zero (h : sq x y = 0) : UniformTail x y := by
  intro ε hε
  refine ⟨0, le_rfl, ?_⟩
  simp only [zero_div, tailNorm_zero]
  refine move_small hε (h.le.trans ?_)
  rw [map_div₀, map_pow, map_ofNat]
  positivity

lemma finance_of_approx (h : ∀ ε > (0 : ℝ), ∃ z w : StateFamily B X,
    UniformTail z w ∧ sq z x ≤ algebraMap ℝ _ ε ∧ sq w y ≤ algebraMap ℝ _ ε) :
    UniformTail x y := by
  intro ε hε
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨z, w, g, hz, hw⟩ := h ((ε/3)^2 / 2) (by positivity)
  obtain ⟨R, hR, b⟩ := g (ε/3) hδ
  refine ⟨R, hR, ?_⟩
  filter_upwards [b, move_small hδ hz, move_small hδ hw] with i hi hx hy
  have d := (abs_sub_le_iff.mp (tailNorm_lip_pair (z i) (w i) (x i) (y i) (R / ρ i))).2
  linear_combination hi + hx + hy + (√(B.weight i)) * d

@[simp] lemma finance_run_iff (e : ∀ i, X i ≃ Y i) (x y : StateFamily B X) :
    UniformTail (run e x) (run e y) ↔ UniformTail x y := by
  constructor <;> intro h <;> refine h.of_le (Eventually.of_forall fun i s => ?_)
  · exact (Circuit.tailNorm_run (e i) (x i) (y i) s).ge
  · exact (Circuit.tailNorm_run (e i) (x i) (y i) s).le

lemma UniformTail.run (h : UniformTail x y) (e : ∀ i, X i ≃ Y i) : UniformTail (run e x) (run e y) :=
  (finance_run_iff ..).mpr h

lemma UniformTail.pack (h : UniformTail x y) {z w : StateFamily B Y} (g : UniformTail z w) :
    UniformTail (pack x z) (pack y w) := by
  refine UniformTail.trans (y := StateFamily.pack y z) (h.of_le ?_) (g.of_le ?_)
  · exact Eventually.of_forall fun _ _ => (Circuit.tailNorm_pack_right ..).le
  · exact Eventually.of_forall fun _ _ => (Circuit.tailNorm_pack_left ..).le

@[simp] lemma finance_pack_iff (x y : StateFamily B X) (z w : StateFamily B Y) :
    UniformTail (pack x z) (pack y w) ↔ UniformTail x y ∧ UniformTail z w := by
  refine ⟨fun h => ⟨h.of_le ?_, h.of_le ?_⟩, fun h => h.1.pack h.2⟩
  · exact Eventually.of_forall fun _ _ => Circuit.tailNorm_pack_lower_right ..
  · exact Eventually.of_forall fun _ _ => Circuit.tailNorm_pack_lower_left ..

@[simp] lemma finance_shift_iff (x y : StateFamily B X) (s : ℝ) :
    UniformTail (shift x s) (shift y s) ↔ UniformTail x y := by
  simp only [UniformTail, shift, StateSpace.tailNorm_shift_shift]

lemma UniformTail.shift (h : UniformTail x y) (s : ℝ) :
    UniformTail (shift x s) (shift y s) :=
  (finance_shift_iff ..).mpr h

lemma UniformTail.chord (h : UniformTail x z) (g : UniformTail y w) (t : ι → I) :
    UniformTail (B := B) (X := X) (fun i => chord (x i) (y i) (t i)) (fun i => chord (z i) (w i) (t i)) := by
  intro ε hε
  obtain ⟨R, hR, b, c⟩ := ((eventually_ge_atTop 0).and ((h.eventually hε).and (g.eventually hε))).exists
  refine ⟨R, hR, (b.and c).mono ?_⟩
  rintro i ⟨b', c'⟩
  refine (mul_le_mul_of_nonneg_left (tFee_chord_le' ..) (Real.sqrt_nonneg _)).trans ?_
  have ht : 0 ≤ (t i : ℝ) := (t i).2.1
  have ht' : 0 ≤ 1 - (t i : ℝ) := sub_nonneg.mpr (t i).2.2
  linear_combination (1 - (t i : ℝ)) * b' + (t i : ℝ) * c'

lemma UniformTail.geo (h : UniformTail x z) (g : UniformTail y w) (t : I) :
    UniformTail (geo x y t) (geo z w t) :=
  h.chord g fun _ => t

/-- Anchors with finite squared distance are financed. General version. -/
lemma finance_of_tailNorm_mul_le (fin : ∃ C : ℝ, sq x y ≤ algebraMap ℝ _ C)
    (h : ∀ᶠ i in B.U, ∀ s,
      s * tailNorm (x i) (y i) s ≤ 100 * dist (x i) (y i) ^ 2) :
    UniformTail x y := by
  intro ε hε
  obtain ⟨C, hC⟩ := fin
  obtain ⟨R, hR⟩ := exists_gt (max 0 (100 * (C+1) / ε))
  rw [max_lt_iff] at hR
  refine ⟨R, hR.1.le, ?_⟩
  rw [sq, Scale.eval, ← trim_const] at hC
  filter_upwards [h, trim_le_iff.mp hC 1 zero_lt_one] with i hi b
  apply le_of_mul_le_mul_left _ hR.1
  calc
    _ = (ρ i)^2 * (R / ρ i * tailNorm (x i) (y i) (R / ρ i)) := by
      by_cases g : ρ i = 0
      · simp [g]
      · field_simp
    _ ≤ _ := by
      rw [Real.sq_sqrt (B.nonneg i)]
      have hw := B.nonneg i
      linear_combination (B.weight i) * (hi (R / ρ i)) + 100 * b.le +
        ((div_lt_iff₀ hε).mp hR.2).le

lemma finance_anchor_iff [∀ i, Alphabet (X i)] (b t : ℝ) :
    UniformTail (anchor B X b) (anchor B X t) ↔
      ∃ C : ℝ, sq (anchor B X b) (anchor B X t) ≤ algebraMap ℝ _ C :=
  ⟨UniformTail.sq_finite, fun h => finance_of_tailNorm_mul_le h
    (Eventually.of_forall fun _ => StateSpace.Buffered.tailNorm_anchor _ _ _)⟩

variable [StateSpace.Facts] [∀ i, AddCommGroup (X i)]
    [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]

/-- Grading on live sequences protects tails, via the flow
realization of grading afforded by flag separation. -/
lemma UniformTail.grade (h : UniformTail x y) (hx : x.Admissible) (hy : y.Admissible)
    {e : ∀ i, X i ≃ Q i × K i} (he : Tile e) :
    UniformTail (gradeQuotient e x) (gradeQuotient e y) ∧ UniformTail (gradeKernel e x) (gradeKernel e y) := by
  obtain ⟨l, u, cx, cy⟩ := hx.bounded.pair hy.bounded
  let s : ℝ≥0 := ⟨u - l, sub_nonneg.mpr cx.ordered⟩
  have hs : u - l ≤ (s : ℝ) := le_rfl
  rw [← finance_shift_iff _ _ (s : ℝ), ← finance_pack_iff]
  refine (finance_of_sq_zero (hx.sq_raise cx he hs)).symm.trans
    (UniformTail.trans ?_ (finance_of_sq_zero (hy.sq_raise cy he hs)))
  exact (h.run e).of_le (Eventually.of_forall fun _ _ => StateSpace.tailNorm_raise ..)

end Growth.StateFamily
end OAI.NumberTheory.Transcendence.Schanuel
