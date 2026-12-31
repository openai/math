module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Bracket

/-!
# Matrix support estimates for the translated center

These are used to pass from finite monomial blocks to ray gauges. A
one-sided bound is enough.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC Filter AddMonoidAlgebra
open scoped Topology

variable {R : Type} [CommRing R] {s : Scale} {X Y : Space s}

abbrev Track (X : Space s) := (i : s.ι) → X.basis i → ℝ

def pairTrack (x : Track X) (y : Track Y) : Track (X.tensor Y) :=
  fun i a => x i a.1 + y i a.2

def mark (s : Scale) (a r : ℝ) : Track (line s a) :=
  fun i j => r * (j.val / (s.K i : ℝ))

/-- Reach backwards, i.e., excess source weight along nonvanishing entries. -/
def Reach (A : Mat X Y R) (x : Track X) (y : Track Y) (d : ℝ) : Prop :=
  ∀ u : ℝ, d < u → ∀ᶠ i in s.U, ∀ j k, A i k j ≠ 0 → x i j ≤ y i k + u

lemma reach_lim {A : Mat X Y R} {x : Track X} {y : Track Y} {d : ℝ} (f : s.ι → ℝ)
    (hf : Tendsto f s.U (𝓝 d))
    (h : ∀ᶠ i in s.U, ∀ j k, A i k j ≠ 0 → x i j ≤ y i k + f i) :
    Reach A x y d := by
  intro u hu
  filter_upwards [h, hf.eventually (gt_mem_nhds hu)] with i hi hi' j k hjk
  exact (hi _ _ hjk).trans (add_le_add le_rfl hi'.le)

lemma cutM_support {M I J : Type} [AddCommMonoid M] {f : R[M]} {u : I ↪ M} {v : J ↪ M}
    {j k} (h : cutM u v f k j ≠ 0) : ∃ p, f.coeff p ≠ 0 ∧ v k + p = u j := by
  obtain ⟨_, hq, p, hp, he⟩ := coeff_mul_ne h
  obtain rfl := coeff_single_ne hq
  exact ⟨p, hp, he⟩

variable {a b c d t : ℝ}

lemma slide_reach {r : ℝ} {f : s.ι → R[PairN]} (u : s.ι → ℝ)
    (hu : Tendsto u s.U (𝓝 d))
    (hf : ∀ᶠ i in s.U, On (fun p => r * (p.2 / (s.K i : ℝ)) ≤ u i) (f i)) :
    Reach (slideM s a b f) (mark s a r) (mark s b r) d := by
  refine reach_lim u hu ?_
  filter_upwards [hf] with i h j k he
  obtain ⟨p, hp, e⟩ := cutM_support he
  have e₂ : j.val = k.val + p.2 := congrArg Prod.snd e.symm
  rw [mark, mark, e₂, Nat.cast_add, add_div, mul_add]
  exact add_le_add le_rfl (h hp)


lemma slide_near {f : s.ι → R[PairN]} (n k : s.ι → ℕ)
    (hn : Tendsto (fun i => (n i : ℝ) / s.K i) s.U (𝓝 d))
    (hk : Tendsto (fun i => (k i : ℝ) / s.K i) s.U (𝓝 t))
    (hf : ∀ᶠ i in s.U, On (fun p => p.2 ≤ n i + k i ∧ n i ≤ p.2 + k i) (f i))
    (r : ℝ) :
    Reach (slideM s a b f) (mark s a r) (mark s b r) (r * d + |r| * t) := by
  refine slide_reach _ ((hn.const_mul _).add (hk.const_mul _)) ?_
  filter_upwards [hf] with i h p hp
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← sub_le_iff_le_add', ← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨?_, ?_⟩) (abs_nonneg _)
  · exact sub_le_iff_le_add'.mpr (by exact_mod_cast (h hp).1)
  · exact sub_le_iff_le_add'.mpr (by exact_mod_cast (h hp).2)

lemma slide_coarse {f : s.ι → R[PairN]} (ht : 0 ≤ t)
    (hf : ∀ᶠ i in s.U, Homog wt (wid s i t) (f i))
    (r : ℝ) :
    Reach (slideM s a b f) (mark s a r) (mark s b r) (|r| * t) := by
  rw [← zero_add (|r| * t), ← mul_zero r]
  refine slide_near (fun _ => 0) (fun i => wid s i t) (by simp) (wid_tends s ht) ?_ _
  filter_upwards [hf] with i h p hp
  simp [← h hp, wt_apply]

private def sumY : Two →+ ℕ where
  toFun a := a.1.2 + a.2.2
  map_zero' := rfl
  map_add' _ _ := add_add_add_comm ..

/-- Diagonal bracket: exact total monomial change. -/
lemma diag_reach (ht : 0 ≤ t) (r : ℝ) :
    Reach (brM (R := R) s a b c d 1 t)
      (pairTrack (mark s a r) (mark s b r))
      (pairTrack (mark s c r) (mark s d r)) (r * t) := by
  refine reach_lim _ ((wid_tends s ht).const_mul _) ?_
  refine .of_forall fun i j k hj => ?_
  obtain ⟨p, hp, e⟩ := cutM_support hj
  have hw : Homog sumY 1 (br (R := R) 1) := by
    rw [br_eq]
    exact .sub (.single rfl _) (.single rfl _)
  have hep := congrArg sumY e.symm
  rw [map_add, (hw.pow (wid s i t)) hp, smul_eq_mul, mul_one] at hep
  change j.1.val + j.2.val = k.1.val + k.2.val + _ at hep
  simp only [pairTrack, mark, ← mul_add, ← add_div, ← Nat.cast_add, hep]
  exact le_rfl


end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
