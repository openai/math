module

public import OAI.RepresentationTheory.Langlands.CartanCone.Cone
public import OAI.NumberTheory.Langlands.MGL.Congruence
import OAI.NumberTheory.Langlands.MGL.Cartan
import OAI.NumberTheory.Langlands.MGL.Elimination

/-!
# Cartan cone for GL

Use all decreasing (weakly) exponent vectors with entries from −1, 0, 1
as generators. Then degree filtration on diagonal elements just bounds
the max absolute exponent.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

open RepresentationTheory.Langlands

variable {n : ℕ} (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

namespace Cone

def Steps (n : ℕ) : Set (Fin n → ℤ) :=
  {s | Antitone s ∧ ∀ i, -1 ≤ s i ∧ s i ≤ 1}

instance : Finite (Steps n) :=
  ((Set.Finite.pi' (fun _ : Fin n => Set.finite_Icc (-1 : ℤ) 1)).subset
    (show Steps n ⊆ _ from fun _ h => h.2)).to_subtype

instance : Fintype (Steps n) := Fintype.ofFinite _

def expo (a : Steps n → ℕ) (i : Fin n) : ℤ :=
  ∑ s, a s * s.val i

lemma expo_add (a b : Steps n → ℕ) : expo (a+b) = expo a + expo b := by
  ext
  simp [expo, add_mul, Finset.sum_add_distrib]

lemma expo_anti (a : Steps n → ℕ) : Antitone (expo a) :=
  fun _ _ h => Finset.sum_le_sum (fun s _ =>
    mul_le_mul_of_nonneg_left (s.property.1 h) (Int.natCast_nonneg _))

lemma expo_bound (a : Steps n → ℕ) (i : Fin n) :
    |expo a i| ≤ ((∑ s, a s : ℕ) : ℤ) := by
  rw [Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  exact mul_le_of_le_one_right (Int.natCast_nonneg _) (abs_le.mpr (s.property.2 i))

lemma expo_surj (e : Fin n → ℤ) (he : Antitone e) (m : ℕ) (hb : ∀ i, |e i| ≤ m) :
    ∃ a, (∑ s, a s) ≤ m ∧ expo a = e := by
  classical
  induction m generalizing e with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    ext i
    simpa [expo, eq_comm] using hb i
  | succ m ih =>
    let s (i) := min 1 (max (-1) (e i))
    let t : Steps n := ⟨s, fun _ _ h => min_le_min le_rfl (max_le_max le_rfl (he h)),
      fun i => by unfold s; omega⟩
    obtain ⟨a, ha, he'⟩ := ih (e - s)
      (fun i j h => by have := he h; simp only [Pi.sub_apply, s]; omega)
      (fun i => by have := abs_le.mp (hb i); simp only [Pi.sub_apply, s, abs_le]; omega)
    let b (r) := if r = t then 1 else 0
    have heq : expo b = s := by
      ext
      simp [expo, b, ite_mul, t]
    refine ⟨a+b, ?_, by rw [expo_add, he', heq, sub_add_cancel]⟩
    simpa [b, Finset.sum_add_distrib] using Nat.add_le_add_right ha 1

def q : ℝ := ‖(uniformizer K : K)‖

def D (e : Fin n → ℤ) : MGL n K :=
  diag (fun i => uniformizer K ^ e i)

lemma q_pos : 0 < q K := norm_pos_iff.mpr (uniformizer K).ne_zero

lemma q_anti : StrictAnti (fun z : ℤ => q K ^ z) :=
  zpow_right_strictAnti₀ (q_pos K) (isUnif_uniformizer K).norm_lt_one

lemma D_add (a b : Fin n → ℤ) : D K (a+b) = D K a * D K b := by
  unfold D
  rw [← map_mul]
  exact congrArg _ (funext fun i => zpow_add _ _ _)

lemma D_neg (a : Fin n → ℤ) : D K (-a) = (D K a)⁻¹ := by
  unfold D
  rw [← map_inv]
  exact congrArg _ (funext fun i => zpow_neg _ _)

def NormLE (g : MGL n K) (m : ℕ) : Prop :=
  ∀ i j, ‖g.val i j‖ ≤ q K ^ (-(m : ℤ))

lemma normLE_D (e : Fin n → ℤ) (m : ℕ) :
    NormLE K (D K e) m ↔ ∀ i, -(m : ℤ) ≤ e i := by
  simp only [NormLE, D, val_diag]
  constructor
  · intro h i
    apply (q_anti K).le_iff_ge.mp
    simpa [q] using h i i
  · intro h i j
    by_cases hij : i = j
    · subst j
      simpa [q] using (q_anti K).antitone (h i)
    · simpa [hij] using zpow_nonneg (q_pos K).le (-(m : ℤ))

variable {K}

lemma NormLE.mul {g h : MGL n K} {a b} (hg : NormLE K g a) (hh : NormLE K h b) :
    NormLE K (g*h) (a+b) := by
  intro i j
  rw [Units.val_mul, Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_nonneg (q_pos K).le _)
    (fun k _ => ?_)
  rw [norm_mul, Nat.cast_add, neg_add, zpow_add₀ (q_pos K).ne']
  exact mul_le_mul (hg i k) (hh k j) (norm_nonneg _) (zpow_nonneg (q_pos K).le _)

def Both (g : MGL n K) (m : ℕ) := NormLE K g m ∧ NormLE K g⁻¹ m

lemma Both.mul {g h : MGL n K} {a b} (hg : Both g a) (hh : Both h b) :
    Both (g*h) (a+b) :=
  ⟨hg.1.mul hh.1, by rw [mul_inv_rev, add_comm]; exact hh.2.mul hg.2⟩

lemma both_K {g : MGL n K} (hg : g ∈ maxK n K) : Both g 0 := by
  simpa [Both, NormLE] using mem_maxK_iff.mp hg

variable (K)

lemma both_D (e : Fin n → ℤ) (m : ℕ) :
    Both (D K e) m ↔ ∀ i, |e i| ≤ m := by
  simp [Both, ← D_neg, normLE_D, abs_le, forall_and]

lemma both_expo (a : Steps n → ℕ) :
    Both (D K (expo a)) (∑ s, a s) :=
  (both_D _ _ _).mpr (expo_bound a)

lemma degree (g : MGL n K) (m : ℕ) (hg : Both g m) :
    ∃ d, (∑ s, d s) ≤ m ∧
      ∃ u ∈ maxK n K, ∃ v ∈ maxK n K, g = u * D K (expo d) * v := by
  obtain ⟨u, v, e, he, h⟩ := cartan g
  have hbd := ((both_K (maxK _ _ |>.inv_mem u.property)).mul hg).mul
    (both_K (maxK _ _ |>.inv_mem v.property))
  have hb : Both (D K e) m := by simpa [h, mul_assoc, D] using hbd
  obtain ⟨d, hd, rfl⟩ := expo_surj e he m ((both_D _ _ _).mp hb)
  exact ⟨d, hd, _, u.property, _, v.property, h⟩

lemma D_transpose (e : Fin n → ℤ) : (D K e).transpose = D K e :=
  Units.ext (by rw [val_transpose, D, val_diag, Matrix.diagonal_transpose])

lemma contract {m : ℕ} (hm : 0 < m) {e : Fin n → ℤ} (he : Antitone e)
    {u : MGL n K} (hu : u ∈ congrK n K m) (hb : u ∈ borel n K) :
    D K e * u * (D K e)⁻¹ ∈ congrK n K m := by
  refine (mem_congrK_pos hm).mpr (fun i j => ?_)
  refine ((mem_congrK_pos hm).mp hu i j).trans ?_
  rw [← (ordRadius_strictAnti K).le_iff_ge, ordRadius_ord, ordRadius_ord,
    Units.val_mul, Units.val_mul, ← D_neg, D, D, val_diag, val_diag,
    Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Units.val_zpow_eq_zpow_val, Pi.neg_apply]
  rcases lt_trichotomy i j with h | h | h
  · rw [Matrix.one_apply_ne h.ne, sub_zero, sub_zero, mul_right_comm,
      ← zpow_add₀ (uniformizer K).ne_zero, norm_mul, norm_zpow]
    apply mul_le_of_le_one_left (norm_nonneg _)
    simpa [q] using (q_anti K).antitone (show 0 ≤ e i + -e j from sub_nonneg.mpr (he h.le))
  · subst j
    rw [mul_right_comm, ← zpow_add₀ (uniformizer K).ne_zero, add_neg_cancel, zpow_zero, one_mul]
  · simp [mem_borel.mp hb h]

lemma positive {m : ℕ} (hm : 0 < m) (a b : Steps n → ℕ) {j : MGL n K}
    (hj : j ∈ congrK n K m) :
    ∃ l ∈ congrK n K m, ∃ r ∈ congrK n K m,
      D K (expo a) * j * D K (expo b) = l * D K (expo (a+b)) * r := by
  obtain ⟨u, v, hu, hv, rfl⟩ := iwahori_borel hm hj
  refine ⟨_, contract K hm (expo_anti a) hu u.property, _,
    transpose_mem_congrK (contract K hm (expo_anti b) hv (unip_le_borel v.property)), ?_⟩
  simp [expo_add, D_add, transpose_mul, transpose_inv, D_transpose, mul_assoc]

end Cone

open Cone

/-- The Cartan cone exists at all positive principal congruence levels. -/
public theorem exists_cartanCone (n : ℕ) (K : Type) [NontriviallyNormedField K]
    [LocalFld K] [IsUltrametricDist K] {m : ℕ} (hm : 0 < m) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (CartanCone (congrK n K m) ι) := by
  refine ⟨Steps n, inferInstance, ⟨{
    K := maxK n K
    large := isCompact_maxK _ _
    compact := isCompact_congrK _ _ _
    op := isOpen_congrK _ _ _
    normal := fun _ hk _ hj => conj_mem_congrK hk hj
    diag := fun a => D K (expo a)
    decomp := ?_
    degree := ?_
    diag_zero := ?_
    positive := fun a b _ hj => positive K hm a b hj
  }⟩⟩
  · intro g
    obtain ⟨u, v, e, he, h⟩ := cartan g
    obtain ⟨z, hz⟩ := (Set.finite_range (fun i => |e i|)).bddAbove
    obtain ⟨d, -, rfl⟩ := expo_surj e he z.toNat (fun i =>
      (hz (Set.mem_range_self i)).trans (Int.self_le_toNat z))
    exact ⟨d, _, u.property, _, v.property, h⟩
  · intro a b k hk
    apply degree K
    simpa using ((both_expo K a).mul (both_K hk)).mul (both_expo K b)
  · unfold D
    rw [← map_one (diag (n := n) (R := K))]
    congr 1
    funext
    simp [expo]

end OAI.NumberTheory.Langlands.MGL
