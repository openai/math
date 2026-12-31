module

public import OAI.NumberTheory.Langlands.MGL.BorelDelta

/-!
# Weights on the diagonal of GL

Simple ratio size and a diagonal height, with elementary comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {K : Type} [CommRing K] [TopologicalSpace K] [UnitVol K]

/-- Maximum of 1 and all simple ratio volumes. -/
def ratios (a : Fin n → Kˣ) : ℝ :=
  (max 1 (Finset.univ.sup fun i => Finset.univ.sup fun j =>
    if (i : Fin n).val + 1 = (j : Fin n).val then
      (⟨uvol (a i / a j), (uvol_pos _).le⟩ : NNReal) else 0) : NNReal)

/-- Product of modulus or inverse modulus at each diagonal entry, whichever is larger. -/
def diagWeight (a : Fin n → Kˣ) : ℝ :=
  ∏ i, max (uvol (a i)) (uvol (a i))⁻¹

variable (a : Fin n → Kˣ)

/-! ## Simple ratios -/

set_option backward.isDefEq.respectTransparency.types false in
lemma ratios_le_iff (r : ℝ) :
    ratios a ≤ r ↔
    1 ≤ r ∧ ∀ i j : Fin n, i.val + 1 = j.val → uvol (a i / a j) ≤ r := by
  by_cases hr : 0 ≤ r
  · obtain ⟨r, rfl⟩ : ∃ b : NNReal, r = b := ⟨⟨r,hr⟩,rfl⟩
    simp only [ratios, NNReal.coe_le_coe, max_le_iff, Finset.sup_le_iff, Finset.mem_univ,
      forall_const, NNReal.one_le_coe]
    refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j => ?_)
    split
    · rename_i h
      rw [imp_iff_right h]
      rfl
    · rename_i h
      simp [h]
  · exact iff_of_false (fun h => hr (le_trans (NNReal.coe_nonneg _) h))
      (fun h => hr (zero_le_one.trans h.1))

lemma one_le_ratios : 1 ≤ ratios a :=
  ((ratios_le_iff a _).mp le_rfl).1

lemma ratios_pos : 0 < ratios a := zero_lt_one.trans_le (one_le_ratios a)

lemma le_ratios {i j : Fin n} (hij : i.val + 1 = j.val) :
    uvol (a i / a j) ≤ ratios a :=
  ((ratios_le_iff a _).mp le_rfl).2 _ _ hij

set_option backward.isDefEq.respectTransparency.types false in
lemma ratios_cases :
    ratios a = 1 ∨ ∃ i j : Fin n, i.val + 1 = j.val ∧ uvol (a i / a j) = ratios a := by
  by_contra! h
  have h₁ : 1 < ratios a := lt_of_le_of_ne (one_le_ratios a) (Ne.symm h.1)
  suffices ratios a < ratios a from (lt_irrefl _ this)
  unfold ratios
  rw [NNReal.coe_lt_coe, max_lt_iff]
  refine ⟨h₁, (Finset.sup_lt_iff (ratios_pos a)).mpr fun i _ =>
    (Finset.sup_lt_iff (ratios_pos a)).mpr fun j _ => ?_⟩
  split
  · rename_i hij
    exact show uvol (a i / a j) < ratios a from lt_of_le_of_ne (le_ratios a hij) (h.2 i j hij)
  · exact ratios_pos a

set_option backward.isDefEq.respectTransparency.types false in
@[fun_prop]
lemma continuous_ratios [IsTopologicalRing K] : Continuous (ratios (n := n) (K := K)) := by
  unfold ratios
  refine NNReal.continuous_coe.comp <| continuous_const.max <|
    Continuous.finset_sup_apply fun i _ => Continuous.finset_sup_apply fun j _ => ?_
  split
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact continuous_const

lemma ratios_rev_inv : ratios (fun i => (a i.rev)⁻¹) = ratios a := by
  have h (b : Fin n → Kˣ) : ratios (fun i => (b i.rev)⁻¹) ≤ ratios b := by
    refine (ratios_le_iff ..).mpr ⟨one_le_ratios b, fun i j hij => ?_⟩
    rw [inv_div_inv]
    exact le_ratios b (by simp [Fin.rev]; omega)
  refine le_antisymm (h a) ?_
  simpa using h (fun i => (a i.rev)⁻¹)

lemma le_ratios_pow {i j : Fin n} (hij : i ≤ j) :
    uvol (a i / a j) ≤ ratios a ^ n := by
  suffices uvol (a i / a j) ≤ ratios a ^ (j.val - i.val) from
    this.trans (pow_le_pow_right₀ (one_le_ratios a) (by omega))
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · simp
    let k : Fin n := ⟨j.val - 1, by omega⟩
    have hk : k.val + 1 = j.val := by dsimp [k]; omega
    rw [← div_mul_div_cancel (a i) (a k), map_mul,
      show j.val - i.val = (k.val - i.val) + 1 by omega, pow_succ]
    exact mul_le_mul (ih k (by omega) (by omega)) (le_ratios a hk) (uvol_pos _).le
      (pow_nonneg (ratios_pos a).le _)

lemma ratios_le_snoc (x : Kˣ) : ratios a ≤ ratios (Fin.snoc a x) := by
  refine (ratios_le_iff ..).mpr ⟨one_le_ratios _, fun i j hij => ?_⟩
  simpa using le_ratios (Fin.snoc a x) (i := i.castSucc) (j := j.castSucc) hij

/-! ## Diagonal weight -/

lemma max_inv_ge_one {x : ℝ} (hx : 0 < x) : 1 ≤ max x x⁻¹ :=
  (le_total 1 x).elim (fun h => h.trans (le_max_left ..))
    (fun h => ((one_le_inv₀ hx).mpr h).trans (le_max_right ..))

lemma one_le_diagWeight : 1 ≤ diagWeight a :=
  Finset.one_le_prod₀ (fun _ _ => max_inv_ge_one (uvol_pos _))

lemma diagWeight_pos : 0 < diagWeight a := zero_lt_one.trans_le (one_le_diagWeight _)

lemma uvol_le_diagWeight (i : Fin n) : uvol (a i) ≤ diagWeight a := by
  rw [diagWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine (le_max_left _ (uvol (a i))⁻¹).trans ?_
  exact le_mul_of_one_le_right ((uvol_pos _).le.trans (le_max_left ..))
    (Finset.one_le_prod₀ fun _ _ => max_inv_ge_one (uvol_pos _))

lemma diagWeight_inv : diagWeight a⁻¹ = diagWeight a := by
  unfold diagWeight
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.inv_apply, map_inv, inv_inv, max_comm]

lemma diagWeight_rev : diagWeight (fun i => a i.rev) = diagWeight a :=
  Equiv.prod_comp Fin.revPerm (fun i => max (uvol (a i)) (uvol (a i))⁻¹)

@[fun_prop]
lemma continuous_diagWeight : Continuous (diagWeight (n := n) (K := K)) := by
  unfold diagWeight
  fun_prop (disch := exact fun _ => (uvol_pos _).ne')

lemma diagWeight_snoc (x : Kˣ) :
    diagWeight (Fin.snoc a x) = diagWeight a * max (uvol x) (uvol x)⁻¹ := by
  simp [diagWeight, Fin.prod_univ_castSucc]

lemma borelDelta_le : borelDelta a ≤ diagWeight a ^ (n+n) := by
  let w (i : Fin n) := max (uvol (a i)) (uvol (a i))⁻¹
  have hw i : 1 ≤ w i := max_inv_ge_one (uvol_pos _)
  calc
    borelDelta a = ∏ i, ∏ j, if i < j then uvol (a i) / uvol (a j) else 1 := by
      simp only [borelDelta_apply, Finset.prod_filter]
    _ ≤ ∏ i, ∏ j, w i * w j := by
      have nonneg i j : 0 ≤ if i < j then uvol (a i) / uvol (a j) else 1 := by
        split
        · exact (div_pos (uvol_pos _) (uvol_pos _)).le
        · exact zero_le_one
      refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg (fun j _ => nonneg i j))
        (fun i _ => Finset.prod_le_prod₀ (fun j _ => nonneg i j) (fun j _ => ?_))
      split
      · rw [div_eq_mul_inv]
        exact mul_le_mul (le_max_left ..) (le_max_right ..)
          (inv_pos.mpr (uvol_pos _)).le (zero_le_one.trans (hw _))
      · exact one_le_mul_of_one_le_of_one_le (hw i) (hw j)
    _ = _ := by simp [Finset.prod_mul_distrib, Finset.prod_pow, pow_add, w, diagWeight]

lemma sqrt_borelDelta_le : Real.sqrt (borelDelta a) ≤ diagWeight a ^ n := by
  refine (Real.sqrt_le_iff.mpr ⟨pow_nonneg (diagWeight_pos _).le _, ?_⟩)
  rw [sq, ← pow_add]
  exact borelDelta_le a

lemma one_le_sqrt_mul :
    1 ≤ Real.sqrt (borelDelta a) * diagWeight a ^ n := by
  have := sqrt_borelDelta_le a⁻¹
  rw [map_inv, Real.sqrt_inv, diagWeight_inv] at this
  rw [mul_comm, ← inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (borelDelta_pos _))]
  exact this

end OAI.NumberTheory.Langlands.MGL
