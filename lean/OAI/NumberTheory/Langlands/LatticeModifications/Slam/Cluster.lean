module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.SlamPadding

/-!
# Subcolor clusters

Palette geometry for Paper 4.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slam

set_option autoImplicit false

open Filter
open scoped Topology

variable {Leg : Type} [Fintype Leg] {ι : Type} [Fintype ι]
variable (C : ClockData Leg)

/-- Dyadic rational. -/
def binary (x : ℚ) : Prop := ∃ k : ℕ, ∃ n : ℤ, x * 2^k = n

/-- Index pairs (raw color, subcolor). Projection to raw is the *parent*.
`x` is the family of actual subcolors.

* `mean`: equal weights $2^{-k}$ on each of the subcolors with parent $i$
  purchases the color $i$ (net lengths as specified). We can use these weights
  extending by zero to subcolors of other parents.
* `close`: each subcolor near its parent (prescribed open sets U).
* Optional global reading `fee`: strictly positive weights on **all** subcolors,
  mean lengths again exact. Allows workers from fellow parents at tiny expense.
* In both readings one uses all **interior** raw width rays literally by purchasing
  a positive width on every subcolor. In the second reading even a single
  raw color yields such a ray.
-/
structure Cluster (cols : ι → C.Color)
    (U : ι → Set C.Color) (δ : ℝ) where
  k : ℕ
  x : ι × Fin (2^k) → C.Color
  mean (i J) : ∑ u, C.len (x (i, u)) J = 2^k * C.len (cols i) J
  close (c) : x c ∈ U c.1
  unit (i : ι) : Fin (2^k)
  stock (i) : x (i, unit i) = cols i
  fee : ι → ι × Fin (2^k) → ℚ
  discount (i) : 1-δ < fee i (i, unit i)
  price (i) : C.polar x (fun c ↦ fee i c) = C.len (cols i)
  pos (i c) : 0 < fee i c
  total (i) : ∑ c, fee i c = 1
  binary (i c) : binary (fee i c)

variable {C}

/-- A subcolor lent strictly positive widths on the whole palette. -/
def Funded (δ : ℝ) {X : Type} [Fintype X] (x : X → C.Color) (i : X) : Prop :=
  ∃ q : X → ℚ, 1-δ < q i ∧ C.polar x (fun c ↦ q c) = C.len (x i) ∧
    (∀ c, 0 < q c) ∧ (∑ c, q c) = 1 ∧ ∀ c, binary (q c)

namespace binary

lemma pow_inv (k : ℕ) : binary ((2^k)⁻¹) :=
  ⟨k, 1, by norm_num⟩

lemma nat (n : ℕ) : binary n :=
  ⟨0, n, by simp⟩

lemma add {a b} (ha : binary a) (hb : binary b) : binary (a+b) := by
  obtain ⟨k, n, e⟩ := ha
  obtain ⟨l, m, f⟩ := hb
  refine ⟨k+l, n*2^l + m*2^k, ?_⟩
  push_cast
  rw [← e, ← f, pow_add]
  ring

lemma neg {a} (ha : binary a) : binary (-a) := by
  obtain ⟨k, n, h⟩ := ha
  exact ⟨k, -n, by simp [h]⟩

lemma sub {a b} (ha : binary a) (hb : binary b) : binary (a-b) :=
  by rw [sub_eq_add_neg]; exact ha.add hb.neg

lemma mul {a b} (ha : binary a) (hb : binary b) : binary (a*b) := by
  obtain ⟨k, n, e⟩ := ha
  obtain ⟨l, m, f⟩ := hb
  refine ⟨k+l, n*m, ?_⟩
  push_cast
  rw [← e, ← f, pow_add]
  ring

end binary

variable {U : ι → Set C.Color} {δ : ℝ}

/- Complete seeds to fixed-size clusters with the right local means.
Corrections can be placed near parents by making clusters large. -/

private lemma complete {X : Type} [Fintype X] (cols : ι → C.Color)
    (op : ∀ i, IsOpen (U i)) (hc : ∀ i, cols i ∈ U i)
    (v : ι → X → C.Color) (hv : ∀ i j, v i j ∈ U i) :
    ∃ (k : ℕ) (x : ι × Fin (2^k) → C.Color) (base : X → Fin (2^k)),
      (∀ c, x c ∈ U c.1) ∧
      (∀ i J, ∑ u, C.len (x (i, u)) J = 2^k * C.len (cols i) J) ∧
      ∀ i j, x (i, base j) = v i j := by
  classical
  let n := Fintype.card X
  let drift (i) := (n:ℝ) • C.len (cols i) - ∑ j, C.len (v i j)
  have hm : Tendsto (fun k : ℕ ↦ (2:ℝ)^k - n) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h : ∀ᶠ k : ℕ in atTop,
      ∀ i, C.len (cols i) + ((2:ℝ)^k - n)⁻¹ • drift i ∈ C.len '' U i := by
    rw [eventually_all]
    intro i
    refine Tendsto.eventually ?_
      (C.image_len_mem_nhds _ ((op i).mem_nhds (hc i)))
    simpa using (tendsto_const_nhds (x := C.len (cols i))).add
      (hm.inv_tendsto_atTop.smul (tendsto_const_nhds (x := drift i)))
  obtain ⟨k, hk, h⟩ := ((hm.eventually (eventually_gt_atTop 0)).and h).exists
  change 0 < (2:ℝ)^k - n at hk
  choose q hq eq using h
  let m := 2^k - n
  have hn : n ≤ 2^k := by exact_mod_cast (sub_pos.mp hk).le
  let e : Fin (2^k) ≃ X ⊕ Fin m :=
    Fintype.equivOfCardEq (by simp [m, n, Nat.add_sub_of_le hn])
  let x (c : ι × Fin (2^k)) := Sum.elim (v c.1) (fun _ ↦ q c.1) (e c.2)
  refine ⟨k, x, fun j ↦ e.symm (.inl j), ?_, ?_, fun i j ↦ by simp [x]⟩
  · intro c
    dsimp [x]
    cases e c.2
    · exact hv _ _
    · exact hq _
  intro i j
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_sum_type, x, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, eq, drift, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.sum_apply]
  rw [show (m:ℝ) = 2^k - n by simp [m, Nat.cast_sub hn],
    mul_add, ← mul_assoc _ _ (_ - ∑ j, _), mul_inv_cancel₀ hk.ne']
  ring

/- For each seed color, include an extra color lending to the family.
We arrange weights knowing that in a completed cluster the sum of
lengths over parents has a prescribed value. -/

omit [Fintype Leg] in
private lemma funded {k : ℕ} {x : ι × Fin (2^k) → C.Color}
    (cols : ι → C.Color) (mean : ∀ i J, ∑ u, C.len (x (i, u)) J = 2^k * C.len (cols i) J)
    {a b e : ℚ} (ap : 0 ≤ a) (bp : 0 ≤ b) (ep : 0 < e)
    (ad : binary a) (bd : binary b) (ed : binary e)
    (ae : 1-δ < a) (hs : a + b + e * Fintype.card ι = 1)
    (o z : ι × Fin (2^k))
    (pay : (a:ℝ) • C.len (x o) + (b:ℝ) • C.len (x z) +
      (e:ℝ) • ∑ i, C.len (cols i) = C.len (x o)) :
    Funded δ x o := by
  classical
  let base := e * (2^k)⁻¹
  have pos : 0 < base := by unfold base; positivity
  let q (c) := (if c=o then a else 0) + (if c=z then b else 0) + base
  have da c : 0 ≤ if c=o then a else 0 := by split <;> first | assumption | exact le_rfl
  have db c : 0 ≤ if c=z then b else 0 := by split <;> first | assumption | exact le_rfl
  refine ⟨q, ae.trans_le ?_, ?_, fun c ↦ add_pos_of_nonneg_of_pos
    (add_nonneg (da c) (db c)) pos, ?_, ?_⟩
  · have : a ≤ q o := by
      simpa [q] using add_le_add (add_le_add le_rfl (db o)) pos.le
    exact_mod_cast this
  · refine Eq.trans ?_ pay
    ext J
    simp only [ClockData.polar, LinearMap.coe_mk, AddHom.coe_mk, q,
      Rat.cast_add, apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero, add_mul, ite_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp_rw [mean]
    rw [← Finset.mul_sum]
    simp [base]
    field_simp
  · simp only [q, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    refine Eq.trans ?_ hs
    dsimp [base]
    push_cast
    field_simp
  · intro c
    refine binary.add (binary.add ?_ ?_) (ed.mul (binary.pow_inv k))
    · split; exact ad; simpa using binary.nat 0
    · split; exact bd; simpa using binary.nat 0

private lemma lend {X : Type} [Fintype X] (cols : ι → C.Color)
    (op : ∀ i, IsOpen (U i)) (hc : ∀ i, cols i ∈ U i)
    (v : ι → X → C.Color) (hv : ∀ i j, v i j ∈ U i)
    (hδ : 0 < δ) :
    ∃ (k : ℕ) (x : ι × Fin (2^k) → C.Color) (base : X → Fin (2^k)),
      (∀ c, x c ∈ U c.1) ∧
      (∀ i J, ∑ u, C.len (x (i, u)) J = 2^k * C.len (cols i) J) ∧
      (∀ i j, x (i, base j) = v i j) ∧
      ∀ i j, Funded δ x (i, base j) := by
  classical
  have lim : Tendsto (fun k : ℕ ↦ ((2:ℝ)^k)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).inv_tendsto_atTop
  obtain ⟨p, hp⟩ := (lim.eventually (gt_mem_nhds (lt_min hδ zero_lt_one))).exists
  let b : ℚ := (2^p)⁻¹
  have bp : 0 < b := by unfold b; positivity
  let n := Fintype.card ι
  let S := ∑ i, C.len (cols i)
  have h : ∀ᶠ e : ℝ in 𝓝 0, (b:ℝ)+e*n < min δ 1 ∧
      ∀ i j, C.len (v i j) + (e / (b:ℝ)) • ((n:ℝ) • C.len (v i j) - S) ∈ C.len '' U i := by
    apply Eventually.and
    · have ha : Continuous fun e : ℝ ↦ (b:ℝ)+e*n := by fun_prop
      exact ha.continuousAt.eventually (gt_mem_nhds (by simpa [b] using hp))
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    have ha : Continuous fun e : ℝ ↦
        C.len (v i j) + (e / (b:ℝ)) • ((n:ℝ) • C.len (v i j) - S) := by fun_prop
    exact ha.continuousAt.eventually

      (by
        simp only [zero_div, zero_smul, add_zero]
        exact C.image_len_mem_nhds _ ((op i).mem_nhds (hv i j)))
  have lim' : Tendsto (fun k : ℕ ↦ ((((2^k)⁻¹ : ℚ)):ℝ)) atTop (𝓝 0) := by
    push_cast
    exact lim
  obtain ⟨t, margin, pay⟩ := (lim'.eventually h).exists
  let e : ℚ := (2^t)⁻¹
  choose w hw eq using pay
  obtain ⟨k, x, base, hx, mean, stock⟩ :=
    complete cols op hc (fun i ↦ Sum.elim (v i) (w i))
      (by rintro i (j|j); exact hv i j; exact hw i j)
  refine ⟨k, x, fun j ↦ base (.inl j), hx, mean, fun i j ↦ stock i (.inl j), ?_⟩
  intro i j
  let a := 1 - (b + e*n)
  change (b:ℝ)+(e:ℝ)*n < min δ 1 at margin
  have ap : 0 ≤ a := sub_nonneg.mpr (by exact_mod_cast (lt_min_iff.mp margin).2.le)
  have ae : 1-δ < (a:ℝ) := by
    dsimp [a]
    push_cast
    exact sub_lt_sub_left (lt_min_iff.mp margin).1 1
  refine funded cols mean ap bp.le (show 0 < e by unfold e; positivity)
    (binary.sub (by simpa using binary.nat 1)
      ((binary.pow_inv p).add ((binary.pow_inv t).mul (binary.nat n))))
    (binary.pow_inv p) (binary.pow_inv t) ae (by dsimp [a, n]; ring)
    _ (i, base (.inr j)) ?_
  rw [stock, stock, Sum.elim_inl, Sum.elim_inr, eq]
  ext J
  change (a:ℝ)*_ +
    (b:ℝ)*(C.len (v i j) J + (e:ℝ)/b*((n:ℝ)*_ - S J)) +
    (e:ℝ)*S J = _
  rw [mul_add, ← mul_assoc (b:ℝ), mul_div_cancel₀ _ (by exact_mod_cast bp.ne')]
  dsimp [a]
  push_cast
  ring

/-- Every raw palette can use these subcolor clusters. Even supports
arbitrary finite families of probe colors as requested subcolors (and
earns them global positive weights as well). -/
lemma cluster {X : Type} [Fintype X] (cols : ι → C.Color)
    (op : ∀ i, IsOpen (U i)) (hc : ∀ i, cols i ∈ U i)
    (v : ι → X → C.Color) (hv : ∀ i j, v i j ∈ U i)
    (hδ : 0 < δ) :
    ∃ (B : Cluster C cols U δ) (base : X → Fin (2^B.k)),
      (∀ i j, B.x (i, base j) = v i j) ∧
      ∀ i j, Funded δ B.x (i, base j) := by
  obtain ⟨k, x, t, hx, mean, stock, funds⟩ :=
    lend cols op hc (fun i (j : Option X) ↦ j.elim (cols i) (v i))
      (by rintro i (_|j); exact hc i; exact hv i j) hδ
  choose q disc price pos total bin using fun i ↦ funds i none
  have price' i := (price i).trans (congrArg C.len (stock i none))
  exact ⟨⟨k, x, mean, hx, fun _ ↦ t none, fun i ↦ stock i none, q, disc, price',
      pos, total, bin⟩,
    fun j ↦ t (some j), fun i j ↦ stock i (some j), fun i j ↦ funds i (some j)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Slam
