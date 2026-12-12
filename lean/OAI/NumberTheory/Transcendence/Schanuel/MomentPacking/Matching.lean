module

public import OAI.Analysis.QuasiAdditive
import Mathlib.Combinatorics.Hall.Finite
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ
public import OAI.NumberTheory.Transcendence.Schanuel.Register.MatrixAction

/-!
# Approximating maps of finite abelian groups by permutations

Hall’s theorem extracts a permutation of a finite set from one on a Cartesian product. For
approximately additive maps with an approximate right inverse, this gives a nearby permutation
at the same scale. We apply it to integer matrix actions on finite cyclic groups.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

open Filter MovingFlags

/-! ## Recovering a permutation from a coupling -/

/-- Given an amplified permutation, its projected relation contains a permutation on
the smaller set. -/
lemma exists_matching_perm {X Y : Type*} [Finite X] [Finite Y] [Nonempty Y]
    (p : Equiv.Perm (X × Y)) :
    ∃ e : Equiv.Perm X, ∃ j : X → Y, ∀ x, e x = (p (x, j x)).1 := by
  classical
  let := Fintype.ofFinite Y
  let t (x : X) := Finset.univ.image fun y => (p (x,y)).1
  have h (s : Finset X) : s.card ≤ (s.biUnion t).card := by
    have h := Finset.card_le_card (show (s ×ˢ Finset.univ).image p ⊆ (s.biUnion t) ×ˢ Finset.univ from by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨x,y⟩, hxy, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
        ⟨x, (Finset.mem_product.mp hxy).1, Finset.mem_image.mpr
          ⟨y, Finset.mem_univ _, rfl⟩⟩, Finset.mem_univ _⟩)
    rw [Finset.card_image_of_injective _ p.injective, Finset.card_product,
      Finset.card_product, Finset.card_univ] at h
    exact Nat.le_of_mul_le_mul_right h Fintype.card_pos
  obtain ⟨f, hf, g⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp h
  choose j _ hj using fun x => Finset.mem_image.mp (g x)
  exact ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩,
    j, fun x => (hj x).symm⟩

variable {ι : Type*} {s : Scale ι}

/-- A mesoscopic epimorphism endomap is represented by permutations. -/
lemma _root_.OAI.Analysis.Scale.QuasiAdditive.permute
    {X : ι → Type*} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {f g : ∀ i, X i → X i}
    (hf : s.QuasiAdditive f) (h : s.Near (fun i x => f i (g i x)) (fun _ x => x)) :
    ∃ e : ∀ i, Equiv.Perm (X i), s.Near f (fun i x => e i x) := by
  let p (i : ι) : Equiv.Perm (X i × X i) :=
    { toFun := fun (x,y) => (f i (x - g i y) + y, x - g i y)
      invFun := fun (z,w) => (w + g i (-f i w + z), -f i w + z)
      left_inv := by intro (x,y); simp
      right_inv := by intro (z,w); simp }
  choose e j he using fun i => exists_matching_perm (p i)
  let w (i : ι) (x : X i) := x - g i (j i x)
  have hz := hf.map_add w (fun i x => g i (j i x))
  simp only [w, sub_add_cancel] at hz
  exact ⟨e, hz.trans (((Scale.Near.refl (fun i x => f i (w i x))).add
    (h.comp_right j)).congr_right (fun i x => (he i x).symm))⟩

variable {A : Type*} [Finite A]

/-- Finite error set from Euclidean division coordinate-by-coordinate. -/
private lemma divide {X : Type*} [AddCommGroup X] (π : (A → ℤ) →+ X)
    (hπ : Function.Surjective π) (c : ℤ) (f : X → X) :
    ∃ g : X → X, c ≠ 0 → (∀ x : X, c • x ∈ Set.range f) →
      (Set.range (fun x => f (g x) - x)).encard ≤ ↑(c.natAbs ^ Nat.card A) := by
  by_cases h : c ≠ 0 ∧ ∀ x : X, c • x ∈ Set.range f
  swap
  · exact ⟨id, fun hc hx => (h ⟨hc, hx⟩).elim⟩
  let r : (A → Fin c.natAbs) → X := fun e => π (fun a => -((e a).val : ℤ))
  have h₁ (x : X) : ∃ y, f y - x ∈ Set.range r := by
    obtain ⟨z, rfl⟩ := hπ x
    obtain ⟨y, hy⟩ := h.2 (π (fun a => z a / c))
    let e (a) : Fin c.natAbs := ⟨(z a % c).toNat,
      (Int.toNat_lt (Int.emod_nonneg _ h.1)).mpr (Int.emod_lt _ h.1)⟩
    refine ⟨y, e, ?_⟩
    unfold r
    rw [hy, ← map_zsmul, ← map_sub]
    congr 1
    ext a
    rw [Pi.sub_apply, Pi.smul_apply]
    simp only [e, Int.toNat_of_nonneg (Int.emod_nonneg _ h.1), smul_eq_mul]
    linarith [Int.emod_add_mul_ediv (z a) c]
  choose g hg using h₁
  refine ⟨g, fun _ _ => (Set.encard_le_encard <| Set.range_subset_iff.mpr hg).trans ?_⟩
  rw [← Set.image_univ]
  apply (Set.encard_image_le _ _).trans
  rw [← Set.finite_univ.cast_ncard_eq, Set.ncard_univ, Nat.card_fun, Nat.card_fin]

/-- Sub-growth ensures negligible logarithms at the associated scale. -/
lemma sub_log_small (r : LogScale s.U)
    (hw : ∀ᶠ i in s.U, s.weight i * r.height i = 1)
    (c : ι → ℤ) (hc : r.Sub (seqGerm s.U c)) :
    s.eval (fun i => Real.log (c i).natAbs) = 0 := by
  rw [s.eval_eq_zero_iff, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hw, (r.sub_seqGerm _).mp hc (ε/2) (half_pos hε)] with i hi hci
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (s.nonneg _) (Real.log_natCast_nonneg _))]
  by_cases hz : (c i).natAbs = 0
  · rw [hz, Nat.cast_zero, Real.log_zero, mul_zero]
    exact hε
  have h : Real.log (c i).natAbs ≤ ε/2 * r.height i := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    simpa [Int.norm_eq_abs] using hci
  refine (mul_le_mul_of_nonneg_left h (s.nonneg i)).trans_lt ?_
  rw [mul_left_comm, hi, mul_one]
  exact half_lt_self hε

/-- Cokernel killed by sub-growth integers, bounded number of generators. -/
lemma permute_of_denominator {X : ι → Type*} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {f : ∀ i, X i → X i}
    (π : ∀ i, (A → ℤ) →+ X i) (hπ : ∀ i, Function.Surjective (π i))
    (hf : s.QuasiAdditive f)
    (r : LogScale s.U) (hw : ∀ᶠ i in s.U, s.weight i * r.height i = 1)
    (c : ι → ℤ) (hc : r.Sub (seqGerm s.U c))
    (den : ∀ᶠ i in s.U, c i ≠ 0 ∧ ∀ x : X i, c i • x ∈ Set.range (f i)) :
    ∃ e : ∀ i, Equiv.Perm (X i), s.Near f (fun i x => e i x) := by
  choose g hg using fun i => divide (π i) (hπ i) (c i) (f i)
  refine hf.permute (g := g)
    (Scale.Thin.of_encard_bound (fun i => (c i).natAbs ^ Nat.card A) ?_
      (den.mono fun i hi => hg i hi.1 hi.2))
  simp_rw [Nat.cast_pow, Real.log_pow]
  rw [s.eval_const_mul, sub_log_small r hw c hc, mul_zero]

/-! ## Application to digit bands -/

open Matrix

lemma permute_iAct {J : Type} [Fintype J] [DecidableEq J]
    (digits : ι → ℕ)
    (r : LogScale s.U) (hw : ∀ᶠ i in s.U, s.weight i * r.height i = 1)
    (M : ι → Matrix J J ℤ)
    (small : r.Sub (seqGerm s.U (fun i => (M i).det)))
    (nonzero : ∀ᶠ i in s.U, (M i).det ≠ 0) :
    ∃ e : ∀ i, Equiv.Perm (ComplexDigits (digits i) J),
      s.Near (fun i x => ComplexDigits.iAct (digits i) (M i) x) (fun i x => e i x) := by
  let π (i) : (J ⊕ J → ℤ) →+ ComplexDigits (digits i) J :=
    { toFun := fun z j => (z (.inl j), z (.inr j))
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp }
  refine permute_of_denominator π ?_ (.of_additive (fun i => map_add _))
    r hw (fun i => (M i).det) small ?_
  · intro i x
    refine ⟨Sum.elim (fun j => (x j).1.val) (fun j => (x j).2.val), ?_⟩
    ext <;> simp [π]
  · filter_upwards [nonzero] with i hi
    refine ⟨hi, fun x => ⟨ComplexDigits.iAct _ (M i).adjugate x, ?_⟩⟩
    beta_reduce
    rw [← ComplexDigits.iAct_mul, mul_adjugate]
    funext j
    rw [ComplexDigits.iAct_apply]
    simp [Matrix.smul_apply, Matrix.one_apply]

/-! ## Applying a matrix to each band

Record also that projection and inclusion intertwine the action on a band. -/

variable {J K : Type} [Fintype K] {n m : ℕ}

lemma line_smul (e : Line n →+ Line m) (z : ℤ_[2]) (x : Line n) :
    e (PadicInt.toZModPow n z • x) = PadicInt.toZModPow m z • e x := by
  let u := (PadicInt.toZModPow (max n m) z).val
  have h (t : ℕ) (ht : t ≤ max n m) :
      PadicInt.toZModPow t z = (u : Bits t) := by
    rw [← PadicInt.cast_toZModPow _ _ ht]
    exact ZMod.cast_eq_val _
  rw [h _ (le_max_left ..), h _ (le_max_right ..), Nat.cast_smul_eq_nsmul, map_nsmul,
    Nat.cast_smul_eq_nsmul]

lemma line_pAct (e : Line n →+ Line m) (M : Matrix J K ℤ_[2])
    (x : ComplexDigits n K) (j : J) :
    e (ComplexDigits.pAct n M x j) = ComplexDigits.pAct m M (e ∘ x) j := by
  simp [ComplexDigits.pAct_apply, line_smul]

lemma proj_pAct (a b : ℕ) (h : n = a + b)
    (M : Matrix J K ℤ_[2]) (x : ComplexDigits n K) :
    (ComplexDigits.goodChart a b h _).proj (ComplexDigits.pAct n M x) =
      ComplexDigits.pAct a M ((ComplexDigits.goodChart a b h _).proj x) :=
  funext (line_pAct (Line.goodChart a b h).proj M x)

lemma incl_pAct (a b : ℕ) (h : n = a + b)
    (M : Matrix J K ℤ_[2]) (x : ComplexDigits b K) :
    (ComplexDigits.goodChart a b h _).incl (ComplexDigits.pAct b M x) =
      ComplexDigits.pAct n M ((ComplexDigits.goodChart a b h _).incl x) :=
  funext (line_pAct (Line.goodChart a b h).incl M x)

end OAI.NumberTheory.Transcendence.Schanuel.MomentPacking
