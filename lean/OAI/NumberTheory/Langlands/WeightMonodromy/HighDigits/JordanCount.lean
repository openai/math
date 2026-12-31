module

public import OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Diagonal
public import OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Sharp
import OAI.NumberTheory.Langlands.WD.PureTheoryClosure
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Counting the largest Jordan block via high digits

Paper 7 (`rec:jordan`).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits

open ArithmeticGeometry.Langlands

open _root_.NumberField Module

open WeilDegree _root_.Polynomial Filter

variable {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  {D : WD k W} {w : ℝ}
variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {c : Codec E K}
variable {g : W}

lemma square_coeff_integral (h : ∀ x ∈ D.r.roots g, IsIntegral ℤ x) (n : ℕ) :
    IsIntegral ℤ ((squareMin D g).coeff n) := by
  apply (squareMin D g).isIntegral_coeff_of_factors
    (by rw [(squareMin_monic g D).leadingCoeff]; exact isIntegral_one)
    (IsAlgClosed.splits _)
  exact fun x hx => square_integral g h x ((mem_roots (squareMin_monic ..).ne_zero).mpr hx)

theorem field_exists (h : ∀ x ∈ D.r.roots g, IsIntegral ℤ x) :
    ∃ F : IntermediateField ℚ k, Nonempty (NumberField F) ∧
      ∀ n, (squareMin D g).coeff n ∈ F := by
  classical
  let P := squareMin D g
  let S := P.support.image P.coeff
  let F := IntermediateField.adjoin ℚ (S : Set k)
  have : FiniteDimensional ℚ F := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    intro x hx
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
    exact (square_coeff_integral h n).tower_top
  refine ⟨F, ⟨NumberField.of_module_finite ℚ F⟩, fun n => ?_⟩
  by_cases hn : n ∈ P.support
  · exact IntermediateField.subset_adjoin _ _ (Finset.mem_image_of_mem P.coeff hn)
  · rw [mem_support_iff, not_not] at hn
    change P.coeff n ∈ F
    rw [hn]
    exact F.zero_mem

def Model (D : WD k W) (g : W) (ι : E →+* k) (P : (𝓞 E)[X]) : Prop :=
  P.Monic ∧ P.map (ι.comp (algebraMap (𝓞 E) E)) = squareMin D g

omit [NumberField E] in
theorem model_exists (h : ∀ x ∈ D.r.roots g, IsIntegral ℤ x) (ι : E →+* k)
    (contains : ∀ n, (squareMin D g).coeff n ∈ Set.range ι) :
    ∃ P, Model D g ι P := by
  have : squareMin D g ∈ lifts (ι.comp (algebraMap (𝓞 E) E)) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨x, hx⟩ := contains n
    have hi : IsIntegral ℤ (ι x) := hx.symm ▸ square_coeff_integral h n
    exact ⟨⟨x, (isIntegral_algHom_iff ι.toIntAlgHom ι.injective).mp hi⟩, hx⟩
  obtain ⟨P, e, _, hm⟩ := lifts_and_degree_eq_and_monic this (squareMin_monic ..)
  exact ⟨P, hm, e⟩

variable {ι : E →+* k} {P : (𝓞 E)[X]}

private lemma data (hs : D.Split) (hp : D.Pure w)
    (hg : 0 ≤ deg g) (hw : 0 ≤ w)
    (hm : Model D g ι P) {m} (hl : largest (D.r.ρ g) = m+1) :
    0 < P.natDegree ∧ Consistent P ∧ InDisk P (radius g w) ∧
    commonExponent P (radius g w) = 2*m := by
  obtain ⟨f, hf⟩ := closurepoly_lift P ι
  rw [hm.2] at hf
  have all : ∀ z ∈ (closurepoly P).roots, ∃ ρ ≤ radius g w, HasAllNorm z ρ := by
    intro z hz
    have hz' : f z ∈ (squareMin D g).roots := by
      rw [← hf, (IsAlgClosed.splits _).roots_map]
      exact Multiset.mem_map.mpr ⟨z, hz, rfl⟩
    obtain ⟨ρ, h, e⟩ := square_norm g hp hw hg hz'
    exact ⟨ρ, h, (hasAllNorm_map_iff f).mp e⟩
  obtain ⟨x, hx, hn, hmult⟩ := square_hit g hs hp (m := m) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx' : 0 < (squareMin D g).natDegree :=
      (Multiset.card_pos_iff_exists_mem.mpr ⟨x, hx⟩).trans_le (card_roots' _)
    rwa [← hm.2, hm.1.natDegree_map] at hx'
  · intro z hz
    obtain ⟨ρ, _, h⟩ := all z hz
    exact ⟨ρ, h⟩
  · intro σ z hz
    obtain ⟨j, e⟩ := closurepoly_lift P σ
    have hz' := (mem_roots (hm.1.map _).ne_zero).mpr hz
    rw [← e, (IsAlgClosed.splits _).roots_map, Multiset.mem_map] at hz'
    obtain ⟨z', hz', rfl⟩ := hz'
    obtain ⟨ρ, le, h⟩ := all z' hz'
    exact (h.map j).norm.trans_le le
  · have e : commonExponent P (radius g w) =
        excess ((closurepoly P).map f) (fun z => HasAllNorm z (radius g w)) :=
      (excess_map f (IsAlgClosed.splits _) (fun _ _ => hasAllNorm_map_iff f)).symm
    rw [e, hf]
    apply le_antisymm
    · unfold excess
      refine Finset.sup_le fun y _ => ?_
      exact Nat.sub_le_iff_le_add.mpr ((largest_le_mult _ _).mp
        (size_square g hl.le) y)
    · exact le_trans (Nat.le_sub_one_of_lt hmult) (le_excess hx hn)

def Bounded (f : ℕ → ℕ) : Prop := ∃ C : ℕ, ∀ n, f n ≤ C

lemma bounded_iff {f k} (h : Upper f k) (l : OftenLower f k) :
    Bounded f ↔ k = 0 := by
  constructor
  · rintro ⟨B, b⟩
    by_contra ne
    obtain ⟨C, pos, hw⟩ := l
    have t : Tendsto (fun n : ℕ => C * (n : ℝ)^k) atTop atTop :=
      ((tendsto_pow_atTop ne).comp tendsto_natCast_atTop_atTop).const_mul_atTop pos
    obtain ⟨n, lo, gt⟩ := (hw.frequently.and_eventually
      (t.eventually (eventually_gt_atTop (B : ℝ)))).exists
    exact gt.not_ge (lo.trans (by exact_mod_cast b n))
  · rintro rfl
    obtain ⟨C, _, h⟩ := h
    obtain ⟨a, ha⟩ := eventually_atTop.mp h
    refine ⟨max ⌈C⌉₊ ((Finset.range a).sup f), fun n => ?_⟩
    rcases lt_or_ge n a with hn | hn
    · exact (Finset.le_sup (f := f) (Finset.mem_range.mpr hn)).trans (le_max_right ..)
    · have le : (f n : ℝ) ≤ (⌈C⌉₊ : ℝ) :=
        le_trans (by simpa using ha n hn) (Nat.le_ceil _)
      exact le_trans (by exact_mod_cast le) (le_max_left ..)

/-- Largest block encoded by full count and single count.
`hp`: purity for all conjugates. The coefficient field is
algebraically closed. We take any global integral model of
the square minimal polynomial; use `model_exists` under the
integrality hypothesis, for any number field containing the
coefficients.
-/
theorem jordan (hp : D.Pure w) [Nontrivial D]
    (hw : 0 ≤ w) (hg : 0 ≤ deg g) (hm : Model D g ι P)
    (p : Schedule c (radius g w)) (r : Digits c) :
    let d := largest (D.r.ρ g)
    let f := p.full r (P.map c.int)
    let b := p.single r (P.map c.int)
    let t := 2 * finrank ℚ E * (d - 1)
    Lower f t ∧ Upper f t ∧ (Bounded f ↔ Module.End.IsSemisimple (D.r.ρ g)) ∧
    Upper b t ∧ (p.speed ≤ 1 →
      OftenLower b t ∧
      (d : ℝ) = 1 + logDegree b / (2 * (finrank ℚ E : ℝ)) ∧
      (Bounded b ↔ Module.End.IsSemisimple (D.r.ρ g))) := by
  obtain ⟨m, hl⟩ := Nat.exists_eq_succ_of_ne_zero (largest_pos (D.r.ρ g)).ne'
  have := WD.pureTheory
  obtain ⟨pos, hc, disk, exponent⟩ := data (WD.PureTheory.split hp) hp hg hw hm hl
  dsimp only
  rw [hl, Nat.succ_sub_one, mul_comm 2 (finrank ℚ E), mul_assoc]
  have h := sharp p r hm.1 pos disk
  dsimp only at h
  rw [hc.sum, exponent] at h
  have e : finrank ℚ E * (2*m) = 0 ↔ Module.End.IsSemisimple (D.r.ρ g) := by
    rw [← largest_le_one, hl, mul_eq_zero, mul_eq_zero]
    have : 0 < finrank ℚ E := finrank_pos
    omega
  refine ⟨h.1.1, h.1.2, (bounded_iff h.1.2 h.1.1.often).trans e, h.2, fun hs => ?_⟩
  have s := sharpSingle p r hm.1 pos disk hc hs
  dsimp only at s
  rw [exponent] at s
  refine ⟨s.2.1, ?_, (bounded_iff s.1 s.2.1).trans e⟩
  rw [s.2.2]
  push_cast
  have : 0 < finrank ℚ E := finrank_pos
  field_simp
  ring

end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits
