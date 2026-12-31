module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Bracket
public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
import OAI.NumberTheory.Langlands.PlacesBasic

/-!
# Absolute bounds for powered multipliers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

section

open AddMonoidAlgebra

variable {M R : Type} [AddCommMonoid M] [CommRing R] [Nontrivial R]
  {v : AbsoluteValue R ℝ} {f g : R[M]} {x y : ℝ}

/-- Upper bound on the convolution norm. -/
def PolyBound (v : AbsoluteValue R ℝ) (f : R[M]) (x : ℝ) : Prop :=
  ∀ ⦃h : R[M]⦄ ⦃z : ℝ⦄, (∀ m, v (h.coeff m) ≤ z) → ∀ m, v ((f * h).coeff m) ≤ x * z

namespace PolyBound

lemma cut {I J : Type} (hf : PolyBound v f x)
    {a : I ↪ M} {b : J ↪ M} (j : J) (i : I) :
    v (cutM a b f j i) ≤ x := by
  classical
  rw [cutM, Matrix.of_apply, mul_comm, ← mul_one x]
  refine hf (fun m => ?_) _
  rw [coeff_single, Finsupp.single_apply]
  split <;> simp

lemma coeff (hf : PolyBound v f x) (m : M) : v (f.coeff m) ≤ x := by
  classical
  rw [← mul_one f, ← mul_one x]
  refine hf (fun m => ?_) _
  change v ((single 0 1).coeff m) ≤ _
  rw [coeff_single, Finsupp.single_apply]
  split <;> simp

lemma nonneg (hf : PolyBound v f x) : 0 ≤ x :=
  (v.nonneg _).trans (hf.coeff 0)

omit [Nontrivial R]

lemma mono (hf : PolyBound v f x) (h : x ≤ y) : PolyBound v f y := fun _ _ hz _ =>
  (hf hz _).trans (mul_le_mul_of_nonneg_right h ((v.nonneg _).trans (hz 0)))

lemma zero : PolyBound v (0 : R[M]) 0 := by simp [PolyBound]

lemma one : PolyBound v (1 : R[M]) 1 := by
  intro _ _ h
  simpa

lemma neg (hf : PolyBound v f x) : PolyBound v (-f) x := by
  intro _ _ h m
  simpa using hf h m

lemma add (hf : PolyBound v f x) (hg : PolyBound v g y) :
    PolyBound v (f + g) (x + y) := by
  intro _ _ h m
  rw [add_mul, add_mul, coeff_add]
  exact (v.add_le ..).trans (add_le_add (hf h m) (hg h m))

lemma sub (hf : PolyBound v f x) (hg : PolyBound v g y) :
    PolyBound v (f - g) (x + y) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma add_na (ha : IsNonarchimedean v) (hf : PolyBound v f x) (hg : PolyBound v g x) :
    PolyBound v (f + g) x := by
  intro _ _ h m
  rw [add_mul, coeff_add]
  exact (ha ..).trans (max_le (hf h m) (hg h m))

lemma sub_na (ha : IsNonarchimedean v) (hf : PolyBound v f x) (hg : PolyBound v g x) :
    PolyBound v (f - g) x := by
  rw [sub_eq_add_neg]
  exact hf.add_na ha hg.neg

lemma mul (hf : PolyBound v f x) (hg : PolyBound v g y) : PolyBound v (f * g) (x * y) := by
  intro _ _ h m
  rw [mul_assoc, mul_assoc]
  exact hf (hg h) _

lemma pow (hf : PolyBound v f x) (n : ℕ) : PolyBound v (f ^ n) (x ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma smul (hf : PolyBound v f x) (r : R) : PolyBound v (r • f) (v r * x) := by
  intro _ _ h m
  rw [smul_mul_assoc, coeff_smul, Finsupp.smul_apply, smul_eq_mul, v.map_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf h m) (v.nonneg _)

lemma single [IsCancelAdd M] {r : R} (a : M) (h : v r ≤ x) :
    PolyBound v (single a r) x := by
  refine mono ?_ h
  intro g z hg m
  by_cases he : ∃ b, a + b = m
  · obtain ⟨b, rfl⟩ := he
    rw [coeff_single_mul_add, v.map_mul]
    exact mul_le_mul_of_nonneg_left (hg b) (v.nonneg _)
  · rw [coeff_single_mul_of_forall_add_ne _ _ (not_exists.mp he), v.map_zero]
    exact mul_nonneg (v.nonneg _) ((v.nonneg _).trans (hg m))

variable {I : Type} {s : Finset I} {F : I → R[M]}

lemma sum {r : I → ℝ} (h : ∀ i ∈ s, PolyBound v (F i) (r i)) :
    PolyBound v (∑ i ∈ s, F i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert _ _ hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma sum_na (ha : IsNonarchimedean v) (hx : 0 ≤ x) (h : ∀ i ∈ s, PolyBound v (F i) x) :
    PolyBound v (∑ i ∈ s, F i) x :=
  Finset.sum_induction F (PolyBound v · x) (fun _ _ => add_na ha) (zero.mono hx) h
end PolyBound

end

open OC Filter Real AddMonoidAlgebra
open scoped Topology

variable {F : Type} [Field F] [NumberField F] {s : Scale}

def archFee (t : ℝ) : Place F → ℝ
  | .finite _ => 0
  | .infinite _ => t

lemma archFee_finite (t : ℝ) : ∀ᶠ v : Place F in cofinite, archFee t v = 0 :=
  Place.eventually_iff_finite.mpr (.of_forall fun _ => rfl)

/-- Paper 2 uses ordinary cost bounds supported on finitely many places. -/
structure Paid {X Y : Space s} (A : Mat X Y F) (r : Place F → ℝ) : Prop where
  grade : X.grade = Y.grade
  fin : ∀ᶠ v in cofinite, r v = 0
  finite : ∀ᶠ v : Place F in cofinite, ∀ i y x, v.abv (A i y x) ≤ 1
  cost (v) (t : ℝ) : r v < t → ∀ᶠ i in s.U, ∀ y x, v.abv (A i y x) ≤ exp (t * s.K i)

def FairCost {X Y : Space s} (A : Mat X Y F) : Prop := ∃ r, Paid A r

variable {X Y : Space s} {A : Mat X Y F} {r : Place F → ℝ}

lemma Paid.fair (h : Paid A r) : FairCost A := ⟨_, h⟩

lemma paid_one (hg : X.grade = Y.grade)
    (h : ∀ (v : Place F) i y x, v.abv (A i y x) ≤ 1) :
    Paid A 0 := by
  refine ⟨hg, .of_forall fun _ => rfl, .of_forall h, fun v t ht => ?_⟩
  exact .of_forall fun i y x => (h v i y x).trans
    (one_le_exp (mul_nonneg (show 0 ≤ t from ht.le) (Nat.cast_nonneg _)))

lemma paid_wid (d : ℝ) (b : Place F → ℝ) (hb : ∀ᶠ v in cofinite, b v = 0)
    (he : ∀ v, max d 0 * b v = r v) (hg : X.grade = Y.grade)
    (h : ∀ (v : Place F) i y x, v.abv (A i y x) ≤ exp (b v) ^ wid s i d) :
    Paid A r := by
  refine ⟨hg, hb.mono fun v hv => by rw [← he, hv, mul_zero], ?_, fun v t ht => ?_⟩
  · filter_upwards [hb] with v hv i y x
    simpa [hv] using h v i y x
  · rw [← he] at ht
    filter_upwards [((wid_tends' s d).mul_const (b v)).eventually (gt_mem_nhds ht)]
      with i hi y x
    refine (h v i y x).trans ?_
    have hp : (0 : ℝ) < s.K i := by exact_mod_cast s.K_pos i
    rw [← exp_nat_mul, exp_le_exp, ← div_le_iff₀ hp, mul_div_right_comm]
    exact hi.le


variable {M : Type} [AddCommMonoid M] [IsCancelAdd M]

lemma poly_bin (i j : M) {x y : F} {v : Place F} {b : ℝ}
    (hx : v.abv x ≤ exp b) (hy : v.abv y ≤ exp b) :
    PolyBound v.abv (single i x - single j y) (exp (b + archFee 1 v)) := by
  cases v with
  | finite v =>
    simp only [archFee, add_zero]
    exact PolyBound.sub_na v.isNonarchimedean (.single _ hx) (.single _ hy)
  | infinite v =>
    refine (PolyBound.sub (.single _ hx) (.single _ hy)).mono ?_
    rw [← mul_two, archFee, exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    simpa only [one_add_one_eq_two] using add_one_le_exp 1

lemma poly_bin_one (i j : M) (v : Place F) :
    PolyBound v.abv (single i 1 - single j 1) (exp (archFee 1 v)) := by
  have h : v.abv 1 ≤ exp 0 := by simp
  simpa using poly_bin i j h h

lemma poly_lin (p : F × F) {v : Place F} {b : ℝ}
    (hx : v.abv p.1 ≤ exp b) (hy : v.abv p.2 ≤ exp b) :
    PolyBound v.abv (lin p) (exp (b + archFee 1 v)) := by
  rw [lin_eq]
  exact poly_bin _ _ hx hy


variable {a b c d t : ℝ}

lemma paid_lin {p : F × F} {h : Place F → ℝ}
    (hfin : ∀ᶠ v in cofinite, h v = 0)
    (hp : ∀ v : Place F, v.abv p.1 ≤ exp (h v) ∧ v.abv p.2 ≤ exp (h v))
    (he : ∀ v, max t 0 * (h v + archFee 1 v) = r v) :
    Paid (linM s a b p t) r := by
  refine paid_wid t _ ?_ he rfl ?_
  · filter_upwards [hfin, archFee_finite (F := F) 1] with v hx hy
    simp [hx, hy]
  · exact fun v i y x => ((poly_lin p (hp v).1 (hp v).2).pow _).cut y x

lemma paid_lin_arch {p : F × F} {h : ℝ} (ht : 0 ≤ t)
    (hp : ∀ v : Place F, v.abv p.1 ≤ exp (archFee h v) ∧ v.abv p.2 ≤ exp (archFee h v)) :
    Paid (linM s a b p t) (archFee (t * (h + 1))) :=
  paid_lin (archFee_finite _) hp (by rintro (_|_) <;> simp [archFee, ht])

lemma paid_wid_arch {t h r : ℝ} (he : max t 0 * h = r) (hg : X.grade = Y.grade)
    (hf : ∀ (v : Place F) i y x, v.abv (A i y x) ≤ exp (archFee h v) ^ wid s i t) :
    Paid A (archFee r) :=
  paid_wid t _ (archFee_finite h) (by rintro (_|_) <;> simp [archFee, he]) hg hf


lemma paid_br (q : ℕ) (ht : 0 ≤ t) :
    Paid (brM (R := F) s a b c d q t) (archFee t) := by
  refine paid_wid_arch (t := t) (h := 1) (by simp [ht]) rfl ?_
  intro v i y x
  have h : PolyBound v.abv (br q) (exp (archFee 1 v)) := by
    rw [br_eq]
    exact poly_bin_one _ _ v
  exact (h.pow _).cut y x

lemma paid_phi (q : ℕ) (ht : 0 ≤ t) :
    Paid (phiM (R := F) s a b q t) (archFee t) := by
  refine paid_wid_arch (t := t) (h := 1) (by simp [ht]) rfl ?_
  intro v i y x
  have h : PolyBound v.abv (phi q) (exp (archFee 1 v)) := by
    rw [phi_eq]
    exact poly_bin_one _ _ v
  exact (h.pow _).cut y x

lemma almost_integral (x : F) : ∀ᶠ v : Place F in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (Place.eventually_abv_eq_one hx).mono fun _ hv => hv.le


/-- Chop has a budget zero on every finite place where both coordinates are integral. -/
lemma lin_budget (p : F × F) :
    ∃ r, Paid (linM s a b p t) r ∧ ∀ v : FinPlace F,
      v.toPlace.abv p.1 ≤ 1 → v.toPlace.abv p.2 ≤ 1 → r v.toPlace = 0 := by
  let h (v : Place F) := max 0 (max (v.abv p.1) (v.abv p.2) - 1)
  have fin : ∀ᶠ v in cofinite, h v = 0 := by
    filter_upwards [almost_integral p.1, almost_integral p.2] with v hx hy
    exact max_eq_left (sub_nonpos.mpr (max_le hx hy))
  refine ⟨_, paid_lin fin ?_ (fun _ => rfl), ?_⟩
  · intro v
    exact max_le_iff.mp ((sub_le_iff_le_add.mp (le_max_right ..)).trans (add_one_le_exp _))
  · intro v hx hy
    have : h v.toPlace = 0 := max_eq_left (sub_nonpos.mpr (max_le hx hy))
    simp [this, archFee, FinPlace.toPlace]

lemma fair_lin (p : F × F) : FairCost (linM s a b p t) := by
  obtain ⟨_, h, _⟩ := lin_budget (s := s) (a := a) (b := b) (t := t) p
  exact h.fair


end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
