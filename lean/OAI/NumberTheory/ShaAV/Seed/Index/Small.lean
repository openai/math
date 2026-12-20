module

public import OAI.NumberTheory.ShaAV.Seed.Index.Translates
public import OAI.NumberTheory.ShaAV.Seed.Index.Cells
import OAI.NumberTheory.ShaAV.Polar.FormsDet
import OAI.NumberTheory.ShaAV.Polar.Size
import OAI.NumberTheory.ShaAV.PV.Compact
import OAI.NumberTheory.ShaAV.PV.Biforms
import OAI.NumberTheory.ShaAV.AV.Group
import OAI.NumberTheory.ShaAV.AV.Linear

/-!
# Finding a finite invariant subset

Here we combine the closed-cell criterion and its application to translates,
including the requisite estimates for degrees of the minors. The resulting
finite set has cardinality bounded polynomially in the degree of equations
for the original set.
-/

namespace SAV.Index
open Module OAI.NumberTheory.ShaFiniteness

private lemma diff_charts (X : AV) : ∃ c, DiffCharts X c := by
  obtain ⟨c, -, hc⟩ := X.reg_sub.uniform
  refine ⟨c, ?_, ?_⟩
  · intro x s d
    obtain ⟨g, hn, hg⟩ := hc (x, s)
    exact ⟨fun y => g (y, s) ^ d, pow_ne_zero d hn, fun _ hf =>
      X.restrict_left_mem X (hg.pull hf) s⟩
  · intro s x d
    obtain ⟨g, hn, hg⟩ := hc (s, x)
    exact ⟨fun y => g (s, y) ^ d, pow_ne_zero d hn, fun _ hf =>
      X.restrict_right_mem X (hg.pull hf) s⟩

private lemma low_degree {X : AV} {ι : Type*} [Fintype ι] {c k D : ℕ}
    (hc : DiffCharts X c) (S : Set X)
    (hD : Fintype.card ι * (c * k) ≤ D) :
    LowDegree X (translate S k) ι D := by
  intro I _ _ s x
  choose w hn hw using fun i => hc.left x (s i) k
  have hd : ∑ _i : I, (c * k) ≤ D := by
    simpa using (Nat.mul_le_mul_right (c * k) (Fintype.card_subtype_le (· ∈ I))).trans hD
  refine ⟨_, hd, fun y => ∏ i, w i y, Finset.prod_ne_zero_iff.mpr (fun i _ => hn i), fun v => ?_⟩
  unfold minor
  simp_rw [← Matrix.det_mul_column]
  exact X.forms_det_mem _ fun i j => hw i _ (v j).property

private lemma bounds (n a c : ℕ) :
    ∃ C : ℕ, ∀ d : ℕ, ∃ D : ℕ, d < D ∧
      (c * d + 1) ^ n * (c * (c * d)) ≤ D ∧ (a * D + 1) ^ n < (d + 2) ^ C := by
  let B := (c + 1) * n + (c + (c + 1))
  refine ⟨(a + B) * n + 1, fun d => ?_⟩
  set t := d + 2
  have hd : d < t := by omega
  have ht : 0 < t := by omega
  have big (r : ℕ) : r < t ^ r :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) _)
  have h : c * d < t ^ (c + 1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_lt_of_lt (big c) hd
  refine ⟨t ^ B, ?_, ?_, ?_⟩
  · exact hd.trans_le (by simpa using Nat.pow_le_pow_right ht (by omega : 1 ≤ B))
  · rw [pow_add, pow_mul, pow_add _ c (c + 1)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.mul_le_mul (big c).le h.le)
  · have h' : a * t ^ B < t ^ (a + B) := by
      rw [pow_add _ a B]
      exact Nat.mul_lt_mul_of_pos_right (big a) (by positivity)
    refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
    rw [pow_mul]
    exact Nat.pow_le_pow_left h' n

/-- A finite invariant subset, with polynomial bound depending only on the
embedded abelian variety and the degree of equations for the original subset. -/
public theorem small (X : AV) [X.Simple]
    (spans : ∃ a : ℕ, ∀ D, 0 < D → Spans X D (a * D)) :
    ∃ C : ℕ, ∀ {F K : Amb} (hF : X.Defined F) (T : Twist (X.auto hF))
      (d : ℕ) (S : Set X) (u : X),
      S.Nonempty →
      S ≠ Set.univ →
      (∀ x ∉ S, ∃ f ∈ X.forms d, (∀ y ∈ S, f y = 0) ∧ f x ≠ 0) →
      (∀ g : fixer F, Fixes g.val K → ∀ x ∈ S, T.act g (u + x) - u ∈ S) →
      ∃ Z ⊆ S, Z.Nonempty ∧ Z.Finite ∧ Z.ncard < (d + 2) ^ C ∧
        ∀ g : fixer F, Fixes g.val K → ∀ x ∈ Z, T.act g (u + x) - u ∈ Z := by
  obtain ⟨a, ha⟩ := spans
  obtain ⟨c, hc⟩ := diff_charts X
  obtain ⟨C, hC⟩ := bounds (Fintype.card X.ι) a c
  use C
  intro F K hF T d S u hne hp hcut hstable
  obtain ⟨D, hd, hD, hsize⟩ := hC d
  have cut : Cut X S D := fun x hx => by
    obtain ⟨f, hf, he, hn⟩ := hcut x hx
    exact ⟨d, hd.le, f, hf, hn, he⟩
  obtain ⟨b, hb⟩ := X.exists_forms_basis (c * d)
  have low : LowDegree X (translate S (c * d)) (Fin (finrank ℂ (X.forms (c * d)))) D := by
    apply low_degree hc S
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ (X.finrank_forms_le _)).trans hD
  obtain ⟨σ, nonempty, finite, card⟩ := exists_small_cell b (ha D (by omega)) low cut hne
    (finite_fiber hc hne hp hcut)
  refine ⟨_, fun _ hx => hx.1, nonempty, finite,
    lt_of_le_of_lt (card.trans (X.finrank_forms_le _)) hsize, fun g hg x hx => ?_⟩
  have fixed := signature_fixed T u hstable b
    (fun g i => hb i _ (hF.pv g.property)) g hg x
  exact ⟨hstable g hg x hx.1, fixed.trans hx.2⟩

end SAV.Index
