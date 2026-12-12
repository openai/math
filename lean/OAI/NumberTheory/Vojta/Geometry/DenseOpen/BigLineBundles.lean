module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.FunctionField
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations

/-!
# Budget padding via big lines

Abstracts the accounting with the log-general-type condition on the target
and a big line on the source. We work with rational sections in lines,
padding the tensor budget from the Witt construction. This is to turn a
Jacobian-weighted tensor bound into an actual twisted tensor; no metric
comparisons or slope stability assumptions are needed for this step.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology OAI.NumberTheory.Transcendence.LineBundle

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.ChartTransfer

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

/-- A big line absorbs arbitrary finite sets in sufficiently high powers,
even with a fixed twist. -/
lemma big_clears [CompactSpace X] [QuasiSeparatedSpace X]
    {K : X.Line} (hK : Big K) (M : X.Line) (s : Set X.Fn) (hs : s.Finite) :
    ∀ᶠ L : ℕ in atTop, ∃ t : X.Fn, t ≠ 0 ∧
      ∀ x, ∀ d ∈ s, (K ^ L * M).Regular x (t * d) := by
  filter_upwards [hK.eventually_ratios M hs] with L hL
  obtain ⟨t, -, hne, ht⟩ := hL
  refine ⟨X.atGen t, hne, fun x d hd => ?_⟩
  obtain ⟨u, hu, e⟩ := ht d hd
  rw [mul_comm _ d, ← e]
  exact (hu x).regular

def IsFrame (K : X.Line) (x : X) (a : X.Fn) : Prop :=
  ∃ u : X.Rawˣ, K.RegAt x (u : X.Raw) ∧ X.atGen u = a

/-- A padding rational section, at exponent L, relative to a big line K,
a twist M, a set s of denominators to clear, and a normalization scalar c.
Its key property is regularity after dividing in any local frame. -/
structure Padding (K M : X.Line) (s : Finset X.Fn) (c : X.Fn)
    (L : ℕ) (p : X.Fn) : Prop where
  ne : p ≠ 0
  regular : ∀ x a, IsFrame K x (c * a) →
    ∀ d ∈ insert 1 (s : Set X.Fn), M.Regular x (p * d / a^L)

lemma exists_padding [CompactSpace X] [QuasiSeparatedSpace X]
    {K : X.Line} (hK : Big K) (M : X.Line) (s : Finset X.Fn)
    {c : X.Fn} (hc : c ≠ 0) :
    ∃ L : ℕ, 0 < L ∧ ∃ p, Padding K M s c L p := by
  obtain ⟨L, hL, t, hne, ht⟩ := ((eventually_gt_atTop 0).and
    (big_clears hK M _ (s.finite_toSet.insert 1))).exists
  refine ⟨L, hL, t / c^L, div_ne_zero hne (pow_ne_zero _ hc), ?_⟩
  rintro x a ⟨u, hu, e⟩ d hd
  have h := ((hu.regular_inv (Pi.isUnit_iff.mp u.isUnit x)).pow L).mul (ht x d hd)
  rw [inv_pow, inv_mul_cancel_left, e] at h
  rwa [show t / c^L * d / a^L = ((c * a)⁻¹)^L * (t * d) by
    simp only [div_eq_mul_inv, ← inv_pow, mul_inv, mul_pow]; ac_rfl]

/-! ## Regularity on a big open -/

def Both (x : X) (a : X.Fn) : Prop :=
  a ∈ X.fnLocal x ∧ a⁻¹ ∈ X.fnLocal x

lemma eventually_both_line (M : X.Line) (p : X.Fn) :
    ∀ᶠ x in 𝓝 (genericPoint X), Both x (M.coeff x * p) := by
  filter_upwards [(M.regular_genericPoint p).eventually,
    (M⁻¹.regular_genericPoint p⁻¹).eventually] with x h₁ h₂
  rw [Regular, coeff_inv, ← mul_inv] at h₂
  exact ⟨h₁, h₂⟩

lemma eventually_both (a : X.Fn) :
    ∀ᶠ x in 𝓝 (genericPoint X), Both x a := by
  simpa only [coeff_one, one_mul] using eventually_both_line 1 a

lemma eventually_both_finset (s : Finset X.Fn) :
    ∀ᶠ x in 𝓝 (genericPoint X), ∀ d ∈ s, Both x d := by
  filter_upwards [eventually_all.mpr (fun d : s => eventually_both (X := X) d)]
    with x h d hd
  exact h ⟨d, hd⟩

/-! ## Pulling padding through a partial specialization -/

variable {K M : X.Line} {f : Y ⟶ X} {g : X.Fn → Y.Fn}

local notation "η" => genericPoint Y

/-- Regularity of pullback, even along a non-dominant map. -/
lemma IsEval.regular (h : IsEval f g) (y : Y)
    {a : X.Fn} (ha : M.Regular (f y) a) :
    (f.lineMap M).Regular y (g (M.coeff (f η) * a)) := by
  obtain ⟨s, hs, rfl⟩ := regular_iff.mp ha
  rw [← (at_image_generic f y hs.eventually).toFn, h]
  exact (hs.pull f y).regular

lemma IsEval.ne_zero_line (h : IsEval f g)
    {p : X.Fn} (hp : Both (f η) (M.coeff (f η) * p)) (hne : p ≠ 0) :
    g (M.coeff (f η) * p) ≠ 0 :=
  h.ne_zero hp.1 hp.2 (mul_ne_zero (M.coeff_ne_zero _) hne)

private lemma IsEval.regular_div (h : IsEval f g) (y : Y)
    {p d a : X.Fn} {L : ℕ} (ha : Both (f η) a) (hne : a ≠ 0)
    (hd : d ∈ X.fnLocal (f η)) (hp : M.coeff (f η) * p ∈ X.fnLocal (f η))
    (hr : M.Regular (f y) (p * d / a^L)) :
    (f.lineMap M).Regular y (g (M.coeff (f η) * p) * g d / g a ^ L) := by
  have hr' := at_image_generic f y hr.eventually
  have e : g (M.coeff (f η) * (p * d / a^L)) =
      g (M.coeff (f η) * p) * g d / g a ^ L := by
    rw [eq_div_iff (pow_ne_zero _ (h.ne_zero ha.1 ha.2 hne)),
      ← h.pow ha.1, ← h.mul hp hd, ← h.mul hr' (pow_mem ha.1 L),
      mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hne), mul_assoc]
  rw [← e]
  exact h.regular y hr

variable {s : Finset X.Fn} {c p : X.Fn} {L : ℕ}

/-- Local budget lemma.

Here `q` is the pulled padding. Given an applicable frame on target at `f y`,
we can simultaneously clear the prescribed denominators with a nonzero `r`
*and* afford the budget (`g a ^ L * r`) from `q`.
-/
lemma Padding.budget (hpad : Padding K M s c L p) (h : IsEval f g) (y : Y)
    (hs : ∀ d ∈ s, Both (f η) d) (hp : Both (f η) (M.coeff (f η) * p))
    {a : X.Fn} (ha : Both (f η) a) (hne : a ≠ 0)
    (hf : IsFrame K (f y) (c * a)) :
    let q := g (M.coeff (f η) * p)
    ∃ r : Y.Fn, r ≠ 0 ∧ r ∈ Y.fnLocal y ∧
      (∀ d ∈ s, r * g d ∈ Y.fnLocal y) ∧
      (f.lineMap M).Regular y (q / (g a ^ L * r)) := by
  intro q
  have hq : q ≠ 0 := h.ne_zero_line hp hpad.ne
  have hj : g a ^ L ≠ 0 := pow_ne_zero _ (h.ne_zero ha.1 ha.2 hne)
  let r := (f.lineMap M).coeff y * (q / g a ^ L)
  have hrne : r ≠ 0 := mul_ne_zero ((f.lineMap M).coeff_ne_zero _) (div_ne_zero hq hj)
  have hr (d : X.Fn) (hd : d ∈ insert 1 (s : Set X.Fn)) : r * g d ∈ Y.fnLocal y := by
    have hd' : d ∈ X.fnLocal (f η) := hd.elim
      (fun e => e.symm ▸ one_mem _) (fun h => (hs d h).1)
    dsimp only [r]
    rw [mul_assoc, div_mul_eq_mul_div]
    exact h.regular_div y ha hne hd' hp.1 (hpad.regular _ a hf d hd)
  refine ⟨r, hrne, ?_, fun d hd => hr d (Set.mem_insert_of_mem _ hd), ?_⟩
  · simpa only [h.one, mul_one] using hr 1 (Set.mem_insert _ _)
  · rw [Regular, div_mul_eq_div_div, ← mul_div_assoc, div_self hrne]
    exact one_mem _

/-! ## From a supplied tensor to a twisted tensor -/

section

open WittTransfer MvPolynomial

variable {k F I A J : Type} [Field k] [Field F] [Algebra k F]
  [Fintype I] [DecidableEq I] [Fintype J]
  [Algebra k Y.Fn]
  {Z : TargetData k F I A} {S : Finset F} {v : Eval k F Y.Fn}
  {b : Module.Basis J Y.Fn Ω[Y.Fn⁄k]}

/-- A mark is paid for by `p` at `y`. The inverse-square twist in the
padding is designed so that one inverse twist eventually pays off all
fixed losses in a whole asymptotic tensor supply, and one remains. -/
def Paid (H : Y.Line) (n : ℕ) (p : Y.Fn) (y : Y)
    (c : Chart k Y.Fn J) (m : Mark Z S v c) : Prop :=
  c.R.toSubring ≤ Y.fnLocal y ∧
  let budget := v.g (Z.jac m.a) ^ n * m.r
  budget ≠ 0 ∧ (H^2)⁻¹.Regular y (p / budget)

lemma supply_padding [CompactSpace Y] [QuasiSeparatedSpace Y]
    {B : Type} {c : B → Chart k Y.Fn J} {m : ∀ i, Mark Z S v (c i)}
    {N : ℕ} (hsup : Supply L N b c m)
    {H : Y.Line} (hH : Big H) {q : Y.Fn} (hq : q ≠ 0) :
    ∃ (T : ℕ) (Slots : Type) (_ : Fintype Slots) (P : MvPolynomial (Slots × J) Y.Fn),
      P ≠ 0 ∧ P.totalDegree < (N + 1) * T ∧
      ∀ y i, Paid H L q y (c i) (m i) →
        ∀ d, MvPolynomial.coeff d (inBasis b (c i).b P) / H.coeff y ^ T ∈ Y.fnLocal y := by
  obtain ⟨s, hs⟩ := hsup
  obtain ⟨T₀, h⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
    (big_clears hH 1 _ s.finite_toSet))
  obtain ⟨T, hle, Slots, _, P, hP, hd, hc⟩ := hs T₀
  obtain ⟨hpos, t, ht, hclr⟩ := h T hle
  refine ⟨T, Slots, ‹_›, (t * q^T) • P, smul_ne_zero (mul_ne_zero ht (pow_ne_zero _ hq)) hP,
    lt_of_le_of_lt ((totalDegree_smul_le _ _).trans hd) (by rw [add_mul, one_mul]; omega), ?_⟩
  rintro y i ⟨hR, hne, hr⟩ d
  rw [Regular, coeff_inv, coeff_pow] at hr
  refine coeff_budget _ _ hR _ _ _ _ _ _ (H.coeff_ne_zero _) hne hr ?_ _ _ _ (hc i d)
  simpa only [mul_one, Regular, coeff_pow] using hclr y

end

/-! ## Making a paid chart from pointwise conditions -/

section

open WittTransfer

variable {k F I A J : Type} [Field k] [Field F] [Algebra k F]
  [Fintype I] [DecidableEq I] [Fintype J]
  {Z : TargetData k F I A} {S : Finset F}

def Monomial (y : Y) (z : J → Y.Fn) (b : Y.Fn) : Prop :=
  ∃ u : Y.Fn, u ≠ 0 ∧ Both y u ∧ ∃ e : J → ℕ, b = u * ∏ j, z j ^ e j

lemma exists_paid (π : Y ⟶ Sp k) {H : Y.Line} {q : Y.Fn} {y : Y}
    {t : J → Y.Os y} {z : J → Y.Fn} (ht : π.Chart y t)
    (hz : ∀ j, Y.toFn y (t j) = z j) (hn : ∀ j, z j ≠ 0) :
    letI := π.spFn.toAlgebra
    ∀ (b : Module.Basis J Y.Fn Ω[Y.Fn⁄k]),
    (∀ j, b j = (z j)⁻¹ • KaehlerDifferential.D k Y.Fn (z j)) →
    ∀ (v : Eval k F Y.Fn) (a : A), v.g (Z.jac a) ≠ 0 →
    (∀ i, Monomial y z (v.g (Z.f a i))) →
    ∀ (r : Y.Fn), r ≠ 0 → r ∈ Y.fnLocal y → (∀ d ∈ S, r * v.g d ∈ Y.fnLocal y) →
    (H^2)⁻¹.Regular y (q / (v.g (Z.jac a) ^ L * r)) →
    ∃ (c : Chart k Y.Fn J) (m : Mark Z S v c), c.x = z ∧
      ∀ᶠ x in 𝓝 y, Paid H L q x c m := by
  let := π.spFn.toAlgebra
  intro b hb v a ha hm r hrne hr hclr hreg
  choose u hne hu he using hm
  let s := insert r ((fun d => r * v.g d) '' (S : Set F) ∪
    (Set.range u ∪ Set.range (fun i => (u i)⁻¹)))
  have hs : s.Finite := ((S.finite_toSet.image _).union
    ((Set.finite_range _).union (Set.finite_range _))).insert r
  have hsy : s ⊆ Y.fnLocal y := by
    rintro _ (rfl | ⟨d, hd, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hr
    · exact hclr d hd
    · exact (hu i).1
    · exact (hu i).2
  obtain ⟨R, hzm, hsR, hf, hc, hR⟩ := chart_affine π ht z hz s hs hsy
  let c : Chart k Y.Fn J := ⟨R, hf, z, hzm, hc, hn, b, hb⟩
  let m : Mark Z S v c := ⟨a, r, hsR (.inl rfl), hrne,
    fun d hd => hsR (.inr (.inl ⟨d, hd, rfl⟩)),
    fun i => ⟨u i, hne i,
      hsR (.inr (.inr (.inl ⟨i, rfl⟩))),
      hsR (.inr (.inr (.inr ⟨i, rfl⟩))), he i⟩⟩
  refine ⟨c, m, rfl, ?_⟩
  filter_upwards [hR, hreg.eventually] with x hR' hreg'
  exact ⟨hR', mul_ne_zero (pow_ne_zero _ ha) hrne, hreg'⟩

end

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.ChartTransfer
