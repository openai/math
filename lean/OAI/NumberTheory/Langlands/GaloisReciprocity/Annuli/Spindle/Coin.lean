module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play.Vector
public import OAI.NumberTheory.Langlands.Digit.PeriodAPI

/-!
# Truncation of integral Witt series to finite digit arrays
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands Digit Matrix

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle

open Play

variable {p : ℕ} [Fact p.Prime] (n : ℕ) {I : Type} [Fintype I] [DecidableEq I]

abbrev A (p : ℕ) [Fact p.Prime] := AinfC p

/-- Reduction mod p^n in cell coordinates. -/
def coin : (I → A p) →ₗ[A p] DA p (Vec p n I) where
  toFun a := ∑ i, a i • DA.ι p (Pi.single i 1)
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, mul_smul]

def mint : (I → A p) →ₗ[A p] DLoc p (Vec p n I) :=
  (inc p _).comp (coin n)

lemma coin_apply (a : I → A p) :
    coin n a = ∑ i, a i • DA.ι p (Pi.single i 1) := rfl

lemma coin_single (i : I) (x : A p) :
    coin n (Pi.single i x) = x • DA.ι p (Pi.single i 1) := by
  rw [coin_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ h; rw [Pi.single_eq_of_ne h, zero_smul]
  · simp

lemma eval_mint (i : I) (a : I → A p) :
    DA.loc p (Pi.evalAddMonoidHom _ i) (mint n a) = inc p _ (DA.ofCoeff p n (a i)) := by
  rw [mint, LinearMap.comp_apply, DA.loc_inc, coin_apply]
  simp only [map_sum, map_smul, DA.map_ι, Pi.evalAddMonoidHom_apply]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, ←map_smul]; rfl
  · intro j _ h; simp [Pi.single_eq_of_ne h.symm]
  · simp

lemma mint_zero (a : I → A p) :
    mint n a = 0 ↔ ∀ i, (p : A p) ^ n ∣ a i := by
  constructor
  · intro h i
    apply (DA.ofCoeff_eq_zero ..).mp
    apply DA.inc_injective
    rw [←eval_mint, h, map_zero, map_zero]
  · intro h
    rw [←DA.loc_sum_single (mint n a)]
    exact Finset.sum_eq_zero fun i _ => by
      rw [eval_mint, (DA.ofCoeff_eq_zero ..).mpr (h i), map_zero, map_zero]

lemma mint_eq (a b : I → A p) :
    mint n a = mint n b ↔ ∀ i, (p:A p) ^ n ∣ a i - b i := by
  rw [←sub_eq_zero, ←map_sub, mint_zero]
  rfl

lemma mint_single (i : I) (x : A p) :
    mint n (Pi.single i x) =
      DA.loc p (AddMonoidHom.single (fun _ => C p n) i) (inc p _ (DA.ofCoeff p n x)) := by
  rw [mint, LinearMap.comp_apply, coin_single, DA.loc_inc, DA.ofCoeff_apply, map_smul (DA.map ..), DA.map_ι]
  rfl

lemma coin_int (a : I → ℤ) :
    coin (p:=p) n (fun i => a i) = DA.ι p (fun i => (a i : C p n)) := by
  simp only [coin_apply, Int.cast_smul_eq_zsmul, ←map_zsmul, ←map_sum]
  apply congrArg
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · rw [Pi.smul_apply, Pi.single_eq_same, zsmul_one]
  · intro j _ h
    rw [Pi.smul_apply, Pi.single_eq_of_ne h.symm, smul_zero]
  · simp

lemma coin_mat (a : I → A p) (D : Matrix I I ℤ) (f : Vec p n I →+ Vec p n I)
    (h : ∀ i j, f (Pi.single j 1) i = D i j) :
    coin n (D.map (Int.cast : ℤ → A p) *ᵥ a) = DA.map p f (coin n a) := by
  have e : _ = ∑ j, a j • (fun i => (D i j : A p)) :=
    show D.map (Int.cast : ℤ → A p) *ᵥ a = _ from funext fun i => by
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e, map_sum, coin_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul, map_smul, coin_int, DA.map_ι, show f (Pi.single j 1) = _ from funext (fun i => h i j)]

lemma mint_mat (a : I → A p) (D : Matrix I I ℤ) (f : Vec p n I →+ Vec p n I)
    (h : ∀ i j, f (Pi.single j 1) i = D i j) :
    mint n (D.map (Int.cast : ℤ → A p) *ᵥ a) = DA.loc p f (mint n a) := by
  rw [mint, LinearMap.comp_apply, coin_mat _ _ _ _ h, LinearMap.comp_apply, DA.loc_inc]

lemma mint_frob [PeriodAPI] (a : I → A p) (j : ℤ) :
    locFrob j (mint n a) = mint n (fun i => boxPhi p j (a i)) := by
  rw [mint, LinearMap.comp_apply, locFrob_inc, LinearMap.comp_apply]
  simp only [coin_apply, map_sum, frob_smul, frob_ι]

def chip (p : ℕ) [Fact p.Prime] (j : ℕ) (q : ℚ) : A p :=
  (p : A p) ^ j * boxBracket p q

lemma base_gen :
    std p (DA p (C p n)) = Submodule.span (A p) {inc p _ (DA.ι p 1)} := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := DA.ofCoeff_surjective p n y
    rw [DA.ofCoeff_apply, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨_, rfl⟩)

lemma tread_gen (j : ℕ) {q : ℚ} (hq : 0 ≤ q) :
    tread p (C p n) j (q * logP p) = Submodule.span (A p) {inc p _ (DA.ofCoeff p n (chip p j q))} := by
  rw [tread, bar, shift_q, qshift, base_gen, Submodule.map_span, Submodule.map_span,
    Set.image_singleton, Set.image_singleton, qmul_of_nonneg hq]
  rw [map_smul, DA.loc_inc, DA.map_ι]
  rw [←map_smul, DA.ofCoeff_apply, chip, mul_comm, mul_smul, ←Nat.cast_pow, Nat.cast_smul_eq_nsmul,
    ←map_nsmul]
  rfl

/-- Diagonal spindle on the finite register via finitely many generators. -/
lemma gen (q : I → Fin n → ℚ) (hq : ∀ i j, 0 ≤ q i j) :
    diagonal p (fun i j => q i j * logP p) =
      Submodule.span (A p) (Set.range (fun x : I × Fin n =>
        mint n (Pi.single x.1 (chip p x.2 (q x.1 x.2))))) := by
  rw [Set.range_eq_iUnion, Submodule.span_iUnion, iSup_prod]
  refine iSup_congr fun i => ?_
  dsimp only [stair.cyclic, stair]
  rw [Submodule.map_iSup]
  refine iSup_congr fun j => ?_
  rw [tread_gen _ _ (hq i j), Submodule.map_span, Set.image_singleton, mint_single]
  congr 5
  exact Subsingleton.elim ..

lemma frob_span [PeriodAPI] {J : Type} (g : J → (I → A p)) (a : ℤ) :
    frobRaw a (Submodule.span (A p) (Set.range (fun j => mint n (g j)))) =
      Submodule.span (A p) (Set.range (fun j => mint n (fun i => boxPhi p a (g j i)))) := by
  apply le_antisymm
  · rw [←frobRaw_le (-a), ←frobRaw_add, neg_add_cancel, frobRaw_zero]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe]
    rw [←locFrob_mem (j:=a), ←frobRaw_add, add_neg_cancel, frobRaw_zero, mint_frob]
    exact Submodule.subset_span (Set.mem_range_self j)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe]
    rw [←mint_frob, locFrob_mem]
    exact Submodule.subset_span (Set.mem_range_self j)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle
