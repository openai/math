module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Column

/-!
# Splitting through precision after a comparator

Key step for composing column rules. Paper 4 §§36–37. If independent
columns are sheared and the receiving row heated, this lemma recovers
independent columns. Pay defect depth only in the required amount of
heating, and output precisions can be asymmetric.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play

open ArithmeticGeometry.Langlands

open Digit
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
local notation "R" => AinfC p
variable {V : Type*} [AddCommGroup V] [Module (AinfC p) V]
local notation "Lat" => Submodule R V
variable {ι : Type*}
local notation "All" => Submodule R (ι → V)
open Submodule

variable [DecidableEq ι]
variable {B L L' : ι → Submodule (AinfC p) V} {i j : ι} {q : ℚ}

theorem spot_nonneg (j : ι) (hq : 0 ≤ q) : 0 ≤ (Pi.single j q : ι → ℚ) := by
  intro k
  by_cases h : k = j <;> simp [h, hq]

theorem spot_here (x : ι → V) :
    diag (p := p) (Pi.single j q) x j = boxBracket p q • x j := by
  change boxBracket p _ • x j = _
  rw [Pi.single_eq_same]

theorem spot_other {k : ι} (ne : k ≠ j) (x : ι → V) :
    diag (p := p) (Pi.single j q) x k = x k := by
  change boxBracket p _ • x k = _
  rw [Pi.single_eq_of_ne ne, boxBracket_zero, one_smul]

theorem slide_static (q : ℚ) {r : ℝ} (h : Rail (B j) (L j) r)
    (le : L ≤ B) :
    slide B (Pi.single j q) (columns L) = columns L := by
  ext x
  simp only [slide, mem_inf, mem_comap, mem_columns]
  constructor
  · rintro ⟨hx,u⟩ k
    specialize u k
    by_cases e : k = j
    · subst k
      rw [spot_here] at u
      exact h.clear q (hx j) u
    rwa [spot_other e] at u
  · intro hx
    refine ⟨fun k ↦ le k (hx k), fun k ↦ ?_⟩
    exact (L k).smul_mem _ (hx k)

variable [Fintype ι] [Module ℚ V] {a : ℚ}

private theorem mem_sheared (ok : OK B i j a) {x : ι → V} :
    x ∈ slide B (Pi.single j q) ((columns L).map (shear i j a)) ↔
      x ∈ columns B ∧
      (∀ k, k ≠ j → x k ∈ L k) ∧
      boxBracket p q • x j - a • x i ∈ L j := by
  rw [slide, mem_inf, mem_comap, mem_map]
  refine and_congr_right fun _ ↦ ?_
  let z := shear (p := p) i j (-a) (diag (p := p) (Pi.single j q) x)
  have ez : shear (p := p) i j a z = diag (p := p) (Pi.single j q) x := shear_neg ok.ne ..
  rw [← ez]
  simp only [ok.bij.injective.eq_iff, exists_eq_right, mem_columns]
  have ej : z j = boxBracket p q • x j - a • x i := by
    unfold z
    rw [shear_here, spot_here, spot_other ok.ne, neg_smul, sub_eq_add_neg]
  have ek (k : ι) (ne : k ≠ j) : z k = x k :=
    (shear_other ne _).trans (spot_other ne _)
  rw [← ej]
  constructor
  · exact fun h ↦ ⟨fun k ne ↦ ek k ne ▸ h k, h j⟩
  · rintro ⟨h,g⟩ k
    by_cases e : k = j
    · subst k; exact g
    rw [ek k e]
    exact h k e

/-- Split after a move, on exact input columns. -/
theorem split_exact {r loss : ℝ} {d : ι → ℚ}
    (ne : i ≠ j) (cmp : Comparator (B i) (B j) (L i) (L j) (L' i) (L' j) a r loss)
    (le : L ≤ B) (same : ∀ k, k ≠ i → k ≠ j → L k = L' k)
    (h0 : 0 ≤ d i) (hi : d i ≤ q) (hq : loss < ((q - d i : ℚ) : ℝ) * logP p) :
    Same (noise B d)
      (slide B (Pi.single j q) ((columns L).map (shear i j a))) (columns L') := by
  have ok : OK B i j a := ⟨ne, cmp.map⟩
  -- "back-lift": noisy carry enables realizing the heated helper exactly.
  have lift (x : V) (hx : x ∈ L' j) :
      ∃ v ∈ L i, Pi.single i v ∈ noise B d ∧ boxBracket p q • x - a • v ∈ L j := by
    let t := boxBracket p (q - d i) • x
    obtain ⟨b,hb,c,hc,e⟩ := mem_sup.mp <|
      cmp.cover hq (show t ∈ sink (q - d i) (L' j) from mem_sink.mpr ⟨x,hx,rfl⟩)
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hc
    refine ⟨boxBracket p (d i) • y, (L i).smul_mem _ hy, ?_, ?_⟩
    · exact columns_single (mem_sink.mpr ⟨y, le i hy, rfl⟩)
    · have eq : boxBracket p q • x = boxBracket p (d i) • (b + a • y) := by
        rw [show b + a • y = t from e]
        unfold t
        rw [← mul_smul, ← boxBracket_add p h0 (sub_nonneg.mpr hi), add_sub_cancel]
      rw [eq, smul_comm a, smul_add, add_sub_cancel_right]
      exact (L j).smul_mem _ hb
  apply Same.of_le
  · intro x hx
    obtain ⟨hb,hx',e⟩ := (mem_sheared ok).mp hx
    have hj : x j ∈ L' j := by
      apply cmp.rail.clear q (mem_columns.mp hb j)
      apply cmp.contain
      exact mem_sup.mpr ⟨_,e, a • x i, mem_map.mpr ⟨_,hx' i ne,rfl⟩, sub_add_cancel ..⟩
    obtain ⟨v,hv,w,g⟩ := lift _ hj
    refine mem_sup.mpr ⟨_, ?_, _, w, sub_add_cancel ..⟩
    rw [mem_columns]
    intro k
    rw [Pi.sub_apply]
    by_cases h : k = i
    · subst k
      rw [Pi.single_eq_same, cmp.meet]
      refine ⟨(L i).sub_mem (hx' i ne) hv, ?_⟩
      change a • (x i - v) ∈ L j
      have he := (L j).sub_mem g e
      rw [sub_sub_sub_cancel_left] at he
      rwa [smul_sub]
    rw [Pi.single_eq_of_ne h, sub_zero]
    by_cases kj : k = j
    · subst k; exact hj
    rw [← same k h kj]
    exact hx' k kj
  · intro x hx
    rw [mem_columns] at hx
    obtain ⟨v,hv,w,g⟩ := lift _ (hx j)
    have xi := hx i
    rw [cmp.meet] at xi
    refine mem_sup.mpr ⟨x + Pi.single i v, ?_, _, neg_mem w, add_neg_cancel_right ..⟩
    have faith (k) (h : k ≠ j) : (x + Pi.single i v : ι → V) k ∈ L k := by
      rw [Pi.add_apply]
      by_cases ki : k = i
      · subst k
        rw [Pi.single_eq_same]
        exact (L i).add_mem xi.1 hv
      rw [same k ki h, Pi.single_eq_of_ne ki, add_zero]
      exact hx k
    have ej : (x + Pi.single i v : ι → V) j = x j := by
      rw [Pi.add_apply, Pi.single_eq_of_ne ne.symm, add_zero]
    refine (mem_sheared ok).mpr ⟨mem_columns.mpr ?_, faith, ?_⟩
    · intro k
      by_cases kj : k = j
      · subst k
        rw [ej]
        exact cmp.rail.le (hx j)
      exact le k (faith k kj)
    · rw [ej, Pi.add_apply, Pi.single_eq_same, smul_add, add_comm (a • x i), ← sub_sub]
      exact (L j).sub_mem g xi.2

/-- A shear acts as identity if we ask no precision on the target row. -/
theorem drop_exact (ok : OK B i j a) (h : L ≤ B)
    {d : ι → ℚ} (dj : d j = 0) :
    Same (noise B d) ((columns L).map (shear i j a)) (columns L) := by
  have bump {x : ι → V} (hx : x ∈ columns L) :
      Pi.single j (a • x i) ∈ noise B d := by
    apply columns_single
    rw [dj, sink_zero]
    exact ok.map (mem_map.mpr ⟨_, h i (mem_columns.mp hx i), rfl⟩)
  apply Same.of_le
  · rw [map_le_iff_le_comap]
    intro x hx
    rw [mem_comap, shear_apply]
    exact mem_sup.mpr ⟨_,hx,_,bump hx,rfl⟩
  · intro x hx
    refine mem_sup.mpr ⟨_,mem_map.mpr ⟨_,hx,rfl⟩,_,neg_mem (bump hx),?_⟩
    rw [shear_apply, add_neg_cancel_right]

/-! ### Projections of exact profiles -/

omit [Fintype ι] [Module ℚ V] in
theorem proj_columns (j : ι) (L : ι → Lat) :
    (columns L).map (LinearMap.proj j) = L j := by
  apply le_antisymm
  · exact map_le_iff_le_comap.mpr fun _ hx ↦ mem_columns.mp hx j
  · exact fun _ hx ↦ mem_map.mpr ⟨_, columns_single hx, Pi.single_eq_same ..⟩

theorem proj_sheared (ne : i ≠ j) (a : ℚ) (L : ι → Lat) :
    ((columns L).map (shear i j a)).map (LinearMap.proj j) =
    L j ⊔ (L i).map (a • LinearMap.id) := by
  rw [← map_comp]
  apply le_antisymm
  · rw [map_le_iff_le_comap]
    intro x hx
    rw [mem_comap, LinearMap.comp_apply, LinearMap.proj_apply, shear_here]
    rw [mem_columns] at hx
    exact mem_sup.mpr ⟨_,hx j,a • x i,mem_map.mpr ⟨_,hx i,rfl⟩,rfl⟩
  · apply sup_le
    · intro x hx
      refine mem_map.mpr ⟨_, columns_single hx, ?_⟩
      rw [LinearMap.comp_apply, LinearMap.proj_apply, shear_here, Pi.single_eq_same,
        Pi.single_eq_of_ne ne, smul_zero, add_zero]
    · rw [map_le_iff_le_comap]
      intro x hx
      refine mem_map.mpr ⟨_, columns_single hx, ?_⟩
      rw [LinearMap.comp_apply, LinearMap.proj_apply, shear_here, Pi.single_eq_same,
        Pi.single_eq_of_ne ne.symm, zero_add]
      rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play
