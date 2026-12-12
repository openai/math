module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import OAI.NumberTheory.Transcendence.Tensor.Robust.AmplifyPrice

/-!
# Frobenius estimates with signed permutations

For an additive tensor with subgroup target, consider random
signed permutations that preserve that target. We specialize
to alphabets of exponent two, so all characters are signs.

Two uses, both adaptations of paper I §S.6 and the robust Euclidean
paper §§shared labels and modular approximation of shared labels:

* A table with Frobenius estimates survives pushing through a
  routing kernel that separates in each coset of the subgroup.
  Indeed we can transform the table by a signed permutation to
  get desirable row estimates after the push. This will show,
  using `not_ready_of_discount`, that there cannot be a modular
  approximation with a saving — with archimedean error measured
  in relative Frobenius norm.
* We can use the signed permutations to convert a fixed noisy
  target to an exponentially good approximation to the target,
  by averaging after taking powers (next file).

Throughout, squared norms are more convenient than norms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

open scoped Classical BigOperators ComplexConjugate

namespace Robust

section Energy

variable {X : Type} [Fintype X]

/-- Squared Frobenius norm. -/
def energy (T : X → ℂ) : ℝ := ∑ x, ‖T x‖ ^ 2

theorem energy_nonneg (T : X → ℂ) : 0 ≤ energy T :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_smul (c : ℂ) (T : X → ℂ) :
    energy (c • T) = ‖c‖ ^ 2 * energy T := by
  simp [energy, mul_pow, Finset.mul_sum]

theorem energy_neg (T : X → ℂ) : energy (-T) = energy T := by
  simp [energy]

theorem energy_add (T U : X → ℂ) :
    energy (T + U) ≤ 2 * (energy T + energy U) := by
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
  linarith only [sq_nonneg (‖T x‖ - ‖U x‖)]

theorem energy_sub (T U : X → ℂ) :
    energy (T - U) ≤ 2 * (energy T + energy U) := by
  simpa only [sub_eq_add_neg, energy_neg] using energy_add T (-U)

theorem energy_pi {I : Type} [Fintype I] [DecidableEq I] (T : I → X → ℂ) :
    energy (tpi T) = ∏ i, energy (T i) := by
  simp only [energy, tpi_apply, norm_prod, ← Finset.prod_pow]
  exact (Fintype.prod_sum fun i x => ‖T i x‖ ^ 2).symm

theorem energy_pow (T : X → ℂ) (n : ℕ) :
    energy (tpow T n) = energy T ^ n := by
  simp [tpow, energy_pi]

end Energy

/-! ## Additive layouts -/

variable {X : Type} [AddCommGroup X]

/-- Index group of exponent two, translations local. -/
structure Binary (L : Layout Plane X) : Prop where
  double (x : X) : x + x = 0
  translate (x : X) : L.Local L (· + x)

namespace Binary

variable {L : Layout Plane X}

theorem map (h : Binary L) (f : Plane → Plane) : Binary (L.map f) where
  double := h.double
  translate x := (h.translate x).map f

theorem array {I : Type} {L : I → Layout Plane X}
    (h : ∀ i, Binary (L i)) : Binary (Layout.pi L) where
  double _ := funext fun i => (h i).double _
  translate x _ _ _ e i := (h i).translate (x i) _ (e i)

theorem rel_add (h : Binary L) {p : Plane} {x y z w}
    (ha : L.rel p x y) (hb : L.rel p z w) :
    L.rel p (x + z) (y + w) := by
  apply L.trans (h.translate z _ ha)
  beta_reduce
  rw [add_comm y z, add_comm y w]
  exact h.translate y _ hb

theorem rel_sum (h : Binary L) {p : Plane} {I : Type}
    {s : Finset I} {f g : I → X} (he : ∀ i, L.rel p (f i) (g i)) :
    L.rel p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.rel_add (he i) ih

/-- Every character splits as a product over sites. -/
theorem pure [Finite X] (h : Binary L) (χ : AddChar X ℂ) :
    L.Pure (χ : X → ℂ) := by
  let sites := L.finite_supp.toFinset
  -- projection onto the coordinate at site q
  choose proj hproj using fun (q : Plane) x =>
    L.glue 0 (fun p => if q = p then x else 0)
  refine ⟨sites, 1, fun q x => χ (proj q x), ?_, ?_⟩
  · intro q x y e
    apply congrArg χ
    refine L.separate fun p => L.trans (hproj q x p)
      (L.trans ?_ (L.symm (hproj q y p)))
    split
    · subst p; exact e
    · rfl
  · intro x
    have esum : ∑ q ∈ sites, proj q x = x := by
      refine L.separate fun p => ?_
      by_cases hp : p ∈ L.supp
      · have hp' : p ∈ sites := by simpa [sites]
        simpa [hp'] using h.rel_sum (s := sites) (fun q => hproj q x p)
      · exact L.rel_of_notMem hp _ _
    rw [one_mul]
    apply (congrArg χ esum.symm).trans
    exact (congrArg χ.toMonoidHom (ofAdd_sum sites (proj · x))).trans (map_prod ..)

theorem sign (h : Binary L) (χ : AddChar X ℂ) (x : X) :
    χ x = 1 ∨ χ x = -1 := by
  have : χ x ^ 2 = 1 := by
    rw [sq, ← χ.map_add_eq_mul, h.double, χ.map_zero_eq_one]
  exact sq_eq_one_iff.mp this

end Binary

/-! ## Twirling -/

namespace Twirl

variable (H : AddSubgroup X)

/-- Uniform randomness for twirling. -/
abbrev Seed := H × AddChar (X ⧸ H) ℂ

def phase (s : Seed H) : AddChar X ℂ :=
  s.2.compAddMonoidHom (QuotientAddGroup.mk' H)

/-- Monomial matrix (signed permutation in exponent two) preserving the subgroup indicator. -/
def run (s : Seed H) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun T x := T (x + s.1.val) * phase H s x
  map_add' _ _ := funext fun _ => add_mul ..
  map_smul' _ _ := funext fun _ => mul_assoc ..

theorem run_apply (s : Seed H) (T : X → ℂ) (x : X) :
    run H s T x = T (x + s.1.val) * s.2 (x : X ⧸ H) := rfl

theorem run_ind (s : Seed H) :
    run H s (fun x => ind (x ∈ H)) = (fun x => ind (x ∈ H)) := by
  funext x
  rw [run_apply, AddSubgroup.add_mem_cancel_right (H := H) s.1.property]
  by_cases hx : x ∈ H
  · simp [hx, (QuotientAddGroup.eq_zero_iff x).mpr hx]
  · simp [hx]

theorem divisible {L : Layout Plane X} (hb : Binary L)
    (s : Seed H) {d : ℤ} {T : X → ℂ} (h : ∀ x, DivBy (T x) d)
    (x : X) : DivBy (run H s T x) d := by
  change DivBy (_ * phase H s x) _
  rcases hb.sign (phase H s) x with e | e
  · rw [e, mul_one]
    exact h _
  · rw [e, mul_neg_one]
    exact (h _).neg

variable [Fintype X]

theorem tp {L : Layout Plane X} (hb : Binary L)
    (s : Seed H) {p : ℝ} {T : X → ℂ} (h : TP L T p) :
    TP L (run H s T) p :=
  ((h.pull (hb.translate s.1.val)).mul (hb.pure (phase H s)).tp).mono (add_zero p).le

theorem energy_run (s : Seed H) (T : X → ℂ) :
    energy (run H s T) = energy T := by
  simp only [energy, run_apply, norm_mul, AddChar.norm_apply, mul_one]
  exact Equiv.sum_comp (Equiv.addRight s.1.val) (fun x => ‖T x‖ ^ 2)

/-- Diagonal projection coefficient. -/
def coeff (T : X → ℂ) : ℂ := 𝔼 x : H, T x

theorem expect_run (T : X → ℂ) (x : X) :
    𝔼 s : Seed H, run H s T x = coeff H T * ind (x ∈ H) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp only [run_apply, ← Finset.mul_expect, AddChar.expect_apply_eq_ite,
    QuotientAddGroup.eq_zero_iff]
  by_cases hx : x ∈ H
  · simp only [hx, ite_true, ind_true, mul_one]
    exact Fintype.expect_equiv (Equiv.addLeft (⟨x, hx⟩ : H)) _ (fun y => T y) (fun _ => rfl)
  · simp [hx]

/-- Orthogonality across different support cosets. -/
theorem cross (T : X → ℂ) {x y : X} (h : x - y ∉ H) :
    𝔼 s : Seed H, conj (run H s T y) * run H s T x = 0 := by
  have e (s : Seed H) :
      conj (run H s T y) * run H s T x =
        (conj (T (y + s.1.val)) * T (x + s.1.val)) * s.2 ((x - y : X) : X ⧸ H) := by
    simp [run_apply, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    ring
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp only [e, ← Finset.mul_expect, AddChar.expect_apply_eq_ite, QuotientAddGroup.eq_zero_iff]
  simp [h]

/-- On a transversal, mean-square of sum is at most the relative energy.
This estimate prevents dimension-dependent losses during routing. -/
theorem expect_sq_sum_le (T : X → ℂ) (t : Finset X)
    (h : ∀ x ∈ t, ∀ y ∈ t, x - y ∈ H → x = y) :
    𝔼 s : Seed H, ‖∑ x ∈ t, run H s T x‖ ^ 2 ≤ energy T / Fintype.card H := by
  have e :
      𝔼 s : Seed H, ‖∑ x ∈ t, run H s T x‖ ^ 2 =
        𝔼 s : Seed H, ∑ x ∈ t, ‖run H s T x‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_expect, Complex.ofReal_sum, Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun y hy => Finset.sum_eq_single_of_mem y hy ?_
    exact fun x hx hne => cross H T (hne ∘ h x hx y hy)
  rw [e, ← Finset.univ_product_univ, Finset.expect_product]
  simp only [run_apply, norm_mul, AddChar.norm_apply, mul_one, Fintype.expect_const]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let f := fun z : H × X => z.2 + z.1.val
  have hf : Set.InjOn f (Finset.univ ×ˢ t : Finset (H × X)) := by
    rintro ⟨a, x⟩ hx ⟨b, y⟩ hy e
    change x + a.val = y + b.val at e
    have hd : x - y = b.val - a.val := by rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
    have eq := h x (Finset.mem_product.mp hx).2 y (Finset.mem_product.mp hy).2
      (hd ▸ H.sub_mem b.property a.property)
    subst y
    exact Prod.ext (Subtype.ext (add_left_cancel e)) rfl
  rw [← Finset.sum_product', ← Finset.sum_image (f := fun x => ‖T x‖ ^ 2) hf]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

end Twirl

/-! ## Frobenius table estimates -/

namespace Table

variable {I J : Type} [Fintype I] [Fintype J]

private theorem simultaneous {S : Type} [Fintype S] [Nonempty S] [Nonempty I]
    (g : S → I → ℂ) (a : I → ℝ)
    (h : ∀ i, 𝔼 s : S, ‖g s i‖ ^ 2 ≤ ((2 : ℝ) ^ a i) ^ 2) :
    ∃ s, ∀ i, ‖g s i‖ ≤ (2 : ℝ) ^ (a i + bits I) := by
  let f := fun s i => ‖g s i‖ ^ 2 / ((2 : ℝ) ^ a i)^2
  have hsum : 𝔼 s : S, ∑ i : I, f s i ≤ (Fintype.card I : ℝ) := by
    rw [Finset.expect_sum_comm]
    apply (Finset.sum_le_sum (g := fun _ => 1) _).trans (by simp)
    intro i _
    simp only [f, div_eq_mul_inv, ← Finset.expect_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (h i)
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hsum
  refine ⟨s, fun i => ?_⟩
  rw [Real.rpow_add (by norm_num)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← div_le_iff₀' (by positivity)]
  apply ((Finset.single_le_sum (f := f s)
    (fun _ _ => by dsimp [f]; positivity) (Finset.mem_univ i)).trans hs).trans
  exact ((bits_le_iff I _).mp le_rfl).trans
    (le_self_pow₀ (Real.one_le_rpow (by norm_num) (bits_nonneg _)) (by decide))

variable (H : AddSubgroup X)

/-- Apply twirl to every tensor in a table. -/
def twirled (T : Table I J X) (s : Twirl.Seed H) : Table I J X where
  z i j := Twirl.run H s (T.z i j)
  a := T.a
  d := T.d

omit [Fintype I] in
theorem twirled_row (T : Table I J X) (s : Twirl.Seed H) (i : I) :
    (T.twirled H s).row i = Twirl.run H s (T.row i) := by
  ext
  simp [twirled, row, Twirl.run_apply, Finset.sum_mul]

variable [Fintype X] {T : Table I J X} {L : Layout Plane X}

theorem Plan.twirled (hb : Binary L) {c α β : ℝ}
    (hp : T.Plan L (· ∈ H) c α β) (s : Twirl.Seed H) :
    (T.twirled H s).Plan L (· ∈ H) c α β where
  total x := by
    rw [Table.total]
    simp_rw [twirled_row, Twirl.run_apply]
    rw [← Finset.sum_mul, ← Table.total, hp.total]
    exact congrFun (Twirl.run_ind H s) x
  divisible i j := Twirl.divisible H hb s (hp.divisible i j)
  priced i j := Twirl.tp H hb s (hp.priced i j)

variable [Nonempty I]

/-- Survival for tables meeting the relative energy estimates.
Choose the signed permutation simultaneously for all rows and outputs. -/
theorem survives_of_energy (hb : Binary L)
    (hr : ∀ i, energy (T.row i) ≤ ((2 : ℝ) ^ (-T.a i)) ^ 2 * Fintype.card H) :
    T.Survives L (· ∈ H) (fun x y => x - y ∈ H) := by
  intro Z _ _ M Q d ok hk c α β hp
  refine Exists.elim (simultaneous
    (fun s (iz : I × Z) => ((T.twirled H s).push ok).row iz.1 iz.2)
    (fun iz => -T.a iz.1) ?_) (fun s hs =>
      ⟨_, hp.twirled H hb s, fun i z => by rw [← bits_prod]; exact hs (i, z)⟩)
  · rintro ⟨i, z⟩
    simp_rw [push_row, twirled_row]
    let t := Finset.univ.filter (fun x => ok (x, z))
    have e (w : X → ℂ) :
        (∑ x, w x * ind (ok (x, z))) = ∑ x ∈ t, w x := by
      simp [ind, t, Finset.sum_filter]
    simp_rw [e]
    refine (Twirl.expect_sq_sum_le H (T.row i) t (fun _ hx _ hy =>
      hk.sep z (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)).trans ?_
    exact (div_le_iff₀ (by positivity)).mpr (hr i)

end Table

/-! ## Power compatibility -/

/-- Pointwise subgroup in a power. -/
def many (H : AddSubgroup X) (U : Type) : AddSubgroup (U → X) where
  carrier := { x | ∀ u, x u ∈ H }
  add_mem' hx hy u := H.add_mem (hx u) (hy u)
  zero_mem' _ := H.zero_mem
  neg_mem' hx u := H.neg_mem (hx u)

theorem many_eq (H : AddSubgroup X) (U : Type) :
    many H U = AddSubgroup.pi Set.univ (fun _ => H) :=
  SetLike.ext fun x => by
    change (∀ u, x u ∈ H) ↔ _
    simp [AddSubgroup.mem_pi]

def manyEquiv (H : AddSubgroup X) (U : Type) : (many H U) ≃ (U → H) where
  toFun x u := ⟨x.val u, x.property u⟩
  invFun y := ⟨fun u => (y u).val, fun u => (y u).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype X]

theorem many_card (H : AddSubgroup X) (U : Type) [Fintype U] [DecidableEq U] :
    Fintype.card (many H U) = Fintype.card H ^ Fintype.card U := by
  rw [Fintype.card_congr (manyEquiv ..), Fintype.card_fun]

namespace Table

theorem ready_of_energy
    {I J : Type} [Fintype I] [Fintype J] [Nonempty I] {T : Table I J X}
    (H : AddSubgroup X) {L : Layout Plane X} (hb : Binary L)
    (hr : ∀ i, energy (T.row i) ≤ ((2 : ℝ) ^ (-T.a i)) ^ 2 * Fintype.card H) :
    T.Ready L (· ∈ H) (fun x y => x - y ∈ H) := by
  intro U _ _ f
  refine survives_of_energy (many H U) (Binary.array fun u => hb.map (f u)) ?_
  intro i
  have e : (T.power U).row i = tpi (fun u => T.row (i u)) :=
    funext (power_row T i)
  rw [e, energy_pi, many_card]
  apply (Finset.prod_le_prod₀ (fun _ _ => energy_nonneg _) (fun _ _ => hr _)).trans
  simp only [power, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [Finset.prod_mul_distrib, ← Finset.prod_pow, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow]

end Table

variable (H : AddSubgroup X)

theorem energy_ind :
    energy (fun x => ind (x ∈ H)) = Fintype.card H := by
  simp only [energy, ind, apply_ite (‖·‖), norm_one, norm_zero, ite_pow, one_pow,
    zero_pow (by decide : 2 ≠ 0)]
  simp
  exact (Fintype.card_subtype _).symm

namespace Table

theorem splitTable_ready {L : Layout Plane X} (hb : Binary L)
    {Y Z D : X → ℂ} (hY : Y = fun x => ind (x ∈ H))
    {n : ℕ} (herr : energy (Y - Z - D) ≤ (((2 : ℝ)^n)⁻¹)^2 * energy Y)
    (a b : ℤ) :
    (splitTable Y Z D n a b).Ready L (· ∈ H) (fun x y => x - y ∈ H) := by
  apply ready_of_energy H hb
  have e : energy Y = Fintype.card H := hY ▸ energy_ind H
  rw [← e]
  rintro (_ | _)
  · rw [show (splitTable Y Z D n a b).row false = Y - (Y - Z - D) from
      funext (fun x => splitTable_unmarked ..)]
    apply (energy_sub _ _).trans
    have le : energy (Y - Z - D) ≤ energy Y := herr.trans
      (mul_le_of_le_one_left (energy_nonneg _)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))))
    norm_num [splitTable]
    linarith only [le, energy_nonneg Y]
  · rw [show (splitTable Y Z D n a b).row true = Y - Z - D from
      funext (fun x => splitTable_marked ..)]
    apply herr.trans
    rw [← Real.rpow_natCast _ n, ← Real.rpow_neg (by norm_num)]
    gcongr
    · exact energy_nonneg _
    · norm_num
    · simp [splitTable]

end Table

omit [Fintype X] in
theorem ind_pow (n : ℕ) {Y : X → ℂ} (h : Y = fun x => ind (x ∈ H)) :
    tpow Y n = fun x => ind (x ∈ many H (Fin n)) := by
  subst Y
  funext x
  exact (ind_forall (fun i => x i ∈ H)).symm

/-- Frobenius-error form of the robust obstruction, for binary
subgroup targets admitting the stronger amplification. -/
theorem energy_obstruction [BlockObstruction]
    {L : Layout Plane X} (hb : Binary L)
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w) (htp : TP L Y w)
    (hind : Y = fun x => ind (x ∈ H))
    (ha : Amplifies L Y (fun x y => x - y ∈ H) w)
    {u v : ℕ} {g h : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h) (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ Z D,
      TP (L.pow n) Z ((w - g) * n) →
      TP (L.pow n) D ((w + h) * n) →
      (∀ x, DivBy (Z x) (-↑(u * n))) →
      (∀ x, DivBy (D x) (v * n)) →
      ¬ energy (tpow Y n - Z - D) ≤ (((2 : ℝ)^n)⁻¹)^2 * energy (tpow Y n) := by
  have he (x : X) : Y x ≠ 0 ↔ x ∈ H := by simp [hind, ind]
  filter_upwards [not_ready_of_discount hY htp ha
    (fun _ _ hx hy => H.sub_mem ((he _).mp hx) ((he _).mp hy)) hg hh hgap] with n hno
  intro Z D hZ hD hdZ hdD herr
  apply hno Z D hZ hD hdZ hdD
  simp only [tpow, tpi_ne_zero, he]
  exact Table.splitTable_ready (many H (Fin n)) (Binary.array fun _ => hb)
    (ind_pow H n hind) herr _ _

end Robust
end OAI.NumberTheory.Transcendence.Tensor
