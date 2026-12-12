module

public import OAI.NumberTheory.Transcendence.Arith.Galois

/-! # Elementary Siegel lemma using finitely many conjugates

We consider integral linear systems over the algebraic numbers. A simple
count at infinity suffices for a small-integer-solution lemma in the case
of bounded degree. We use the complex absolute value on all conjugates,
and get an integer solution, without needing a fixed number field or a
bound involving a discriminant. The point is to allow varying entries of
controlled complexity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Shared

open Finset

variable {I J : Type*}


lemma exists_galois_list [Fintype I] (x : I → qbar)
    (d : ℕ) (hd : ∏ i, (minpoly ℚ (x i)).natDegree ≤ d) :
    ∃ g : Fin d → GQ, ∀ σ : GQ, ∃ j, ∀ i, σ (x i) = g j (x i) := by
  classical
  let s i := ((minpoly ℚ (x i)).aroots qbar).toFinset
  have hmem (σ : GQ) i : σ (x i) ∈ s i :=
    Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr
      ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),
        minpoly.aeval_algHom ℚ σ.toAlgHom _⟩)
  let f (σ : GQ) (i : I) : ↥(s i) := ⟨σ (x i), hmem _ _⟩
  have hc : Fintype.card ((i : I) → ↥(s i)) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_pi, Fintype.card_fin]
    refine le_trans (Finset.prod_le_prod fun i _ => ?_) hd
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let y := e ∘ f
  refine ⟨Function.invFun y, fun σ => ⟨y σ, fun i => ?_⟩⟩
  exact congrArg Subtype.val (congrFun (e.injective
    (Function.invFun_eq (f := y) ⟨σ, rfl⟩).symm) i)

lemma finite_galois_range (x : qbar) : (Set.range fun σ : GQ => σ x).Finite := by
  obtain ⟨g,hg⟩ := exists_galois_list (fun _ : Unit => x) _ le_rfl
  refine (Set.finite_range fun i => g i x).subset ?_
  rintro _ ⟨σ, rfl⟩
  obtain ⟨i,h⟩ := hg σ
  exact ⟨i, (h ()).symm⟩

lemma intCast_of_galois_fixed {x : qbar} (hx : IsIntegral ℤ x)
    (hf : ∀ σ : GQ, σ x = x) : ∃ n : ℤ, (n : qbar) = x := by
  obtain ⟨q,rfl⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed x).mpr hf)
  obtain ⟨n,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.tower_bot (algebraMap ℚ qbar).injective hx)
  exact ⟨n, by simp⟩

lemma zero_of_conjugates_small {x : qbar} (hx : IsIntegral ℤ x)
    (h : ∀ σ : GQ, ‖σ x‖ < 1) : x = 0 := by
  let S := (finite_galois_range x).toFinset
  have mem y : y ∈ S ↔ ∃ σ : GQ, σ x = y := (finite_galois_range x).mem_toFinset
  have stable (σ : GQ) (y) (hy : y ∈ S) : σ y ∈ S := by
    obtain ⟨τ, rfl⟩ := (mem y).mp hy
    exact (mem _).mpr ⟨σ * τ, rfl⟩
  by_contra hx0
  have nz y (hy : y ∈ S) : y ≠ 0 := by
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact (map_ne_zero _).mpr hx0
  have hp : IsIntegral ℤ (∏ y ∈ S, y) := IsIntegral.prod _ (by
    intro y hy
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact hx.map σ)
  have hf (σ : GQ) : σ (∏ y ∈ S, y) = ∏ y ∈ S, y := by
    rw [map_prod]
    exact Finset.prod_bij' (fun y _ => σ y) (fun y _ => σ.symm y)
      (stable _) (stable _) (fun _ _ => σ.symm_apply_apply _)
      (fun _ _ => σ.apply_symm_apply _) (fun _ _ => rfl)
  obtain ⟨n, hn⟩ := intCast_of_galois_fixed hp hf
  have hu : ‖(n : qbar)‖ < 1 := by
    rw [hn, norm_prod, ← Finset.prod_const_one (s := S)]
    refine Finset.prod_lt_prod₀ (fun y hy => norm_pos_iff.mpr (nz y hy)) ?_
      ⟨x, (mem _).mpr ⟨1, rfl⟩, h 1⟩
    intro y hy
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact (h σ).le
  change ‖qbar.val (n : qbar)‖ < 1 at hu
  rw [map_intCast, Complex.norm_intCast] at hu
  have : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hu)
  rw [this, Int.cast_zero] at hn
  exact (Finset.prod_ne_zero_iff.mpr nz) hn.symm

private lemma exists_close [Fintype I] [Fintype J] (f : I → J → ℂ)
    {A : ℝ} (hA : 0 ≤ A) (hf : ∀ i j, ‖f i j‖ ≤ A)
    (hc : (4*A+1) ^ (2*Fintype.card J) < (Fintype.card I : ℝ)) :
    ∃ x y, x ≠ y ∧ ∀ j, ‖f x j - f y j‖ < 1 := by
  classical
  let n := ⌊4*A⌋₊ + 1
  let bucket (u : ℝ) (h : |u| ≤ A) : Fin n :=
    ⟨⌊2*(u+A)⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by linarith [le_abs_self u]))⟩
  have close (u v hu hv) (h : bucket u hu = bucket v hv) : |u-v| < 1/2 := by
    obtain ⟨u1,u2⟩ := abs_le.mp hu
    obtain ⟨v1,v2⟩ := abs_le.mp hv
    have u3 := Nat.floor_le (show 0 ≤ 2*(u+A) by linarith)
    have v3 := Nat.floor_le (show 0 ≤ 2*(v+A) by linarith)
    have u4 := Nat.lt_floor_add_one (2*(u+A))
    have v4 := Nat.lt_floor_add_one (2*(v+A))
    rw [show ⌊2*(u+A)⌋₊ = ⌊2*(v+A)⌋₊ from congrArg Fin.val h] at u3 u4
    rw [abs_lt]
    constructor <;> linarith
  have hr' i j := (Complex.abs_re_le_norm _).trans (hf i j)
  have hi' i j := (Complex.abs_im_le_norm _).trans (hf i j)
  let b i j := (bucket _ (hr' i j), bucket _ (hi' i j))
  have hbc : Fintype.card (J → Fin n × Fin n) < Fintype.card I := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul,
      ← Nat.cast_lt (α := ℝ), Nat.cast_pow]
    refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) ?_ _) hc
    unfold n
    push_cast
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  obtain ⟨x,y,hne,hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt b hbc
  refine ⟨x,y,hne,fun j => (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  rw [Complex.sub_re, Complex.sub_im]
  obtain ⟨hr,hi⟩ := Prod.mk.inj (congrFun hxy j)
  linarith [close _ _ (hr' x j) (hr' y j) hr, close _ _ (hi' x j) (hi' y j) hi]

/-- An integral Siegel lemma over the algebraic numbers with integer
solution. Each row has at most d conjugates (shown by listing them
with repetition). A bounds the house of all entries, and B
is the desired bound for the integer solution. The numerical
condition is expressed with powers for simplicity. -/
lemma conjugate_siegel [Fintype I] [Fintype J] (a : I → J → qbar)
    (hint : ∀ i j, IsIntegral ℤ (a i j))
    {d : ℕ} (hd : ∀ i, ∃ g : Fin d → GQ,
      ∀ σ : GQ, ∃ l, ∀ j, σ (a i j) = g l (a i j))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i j (σ : GQ), ‖σ (a i j)‖ ≤ A)
    (hc : (4 * (Fintype.card J * (A * B)) + 1) ^ (2 * (Fintype.card I * d)) <
      B ^ Fintype.card J) :
    ∃ x : J → ℤ, x ≠ 0 ∧ (∀ j, |(x j : ℝ)| ≤ B) ∧ (∀ i, ∑ j, a i j * x j = 0) := by
  classical
  choose g hg using hd
  let n := ⌊B⌋₊ + 1
  have hb (u : Fin n) : (u.val : ℝ) ≤ B :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ u.isLt)).trans (Nat.floor_le hB)
  let f (x : J → Fin n) (r : I × Fin d) : ℂ :=
    ∑ j, qbar.val (g r.1 r.2 (a r.1 j)) * (x j).val
  have hf x r : ‖f x r‖ ≤ Fintype.card J * (A * B) := by
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    apply norm_sum_le_of_le
    intro j _
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (ha _ _ _) (hb _) (by positivity) hA
  obtain ⟨x, y, hne, hxy⟩ := exists_close f (by positivity) hf (by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    exact hc.trans_le (pow_le_pow_left₀ hB
      (by simpa [n] using (Nat.lt_floor_add_one B).le) _))
  refine ⟨fun j => (x j).val - (y j).val, ?_, ?_, fun i => ?_⟩
  · intro h
    exact hne (funext fun j => Fin.ext (by simpa [sub_eq_zero] using congrFun h j))
  · intro j
    push_cast
    rw [abs_le]
    constructor <;> linarith [hb (x j), hb (y j)]
  · apply zero_of_conjugates_small
    · exact IsIntegral.sum _ (fun j _ => (hint i j).mul (isIntegral_algebraMap))
    · intro σ
      obtain ⟨l, hl⟩ := hg i σ
      change ‖qbar.val (σ _)‖ < 1
      simp only [map_sum, map_mul, Int.cast_sub, Int.cast_natCast, hl, map_sub,
        map_natCast, mul_sub, sum_sub_distrib]
      exact hxy (i,l)

end OAI.NumberTheory.Transcendence.Shared
