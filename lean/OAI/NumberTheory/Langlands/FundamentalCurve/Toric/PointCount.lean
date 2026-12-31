module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Point
public import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight
import OAI.NumberTheory.Langlands.PlacesBasic
import Mathlib.Tactic.LinearCombination

/-!
# Conjugate count

Averaging a reduction test over places equals averaging over conjugates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open Filter _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp _root_.NumberField

namespace PointCount

/-- Cofinitely at the rational-prime level, a place-cofinite property holds on
the whole fiber. -/
lemma fibers_cofinite {F : Type} [Field F] [NumberField F]
    {P : FinPlace F → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ q in cofinite, ∀ v : AbovePrime F q, P v.1 := by
  rw [eventually_cofinite] at *
  exact (h.image FinPlace.p).subset (by
    intro q hq
    obtain ⟨v, hv⟩ := not_forall.mp hq
    exact ⟨v.1, hv, v.2⟩)

variable {K : GField}

lemma almost_unit {x : K} (hx : x ≠ 0) :
    ∀ᶠ q in cofinite, ∀ v : AbovePrime K q, v.1.toPlace.abv x = 1 :=
  fibers_cofinite (Place.eventually_iff_finite.mp (Place.eventually_abv_eq_one hx))

lemma lift_int (x : 𝓞 K) (q : Nat.Primes) (w : AbovePrime K q) :
    w.1.toPlace.abv ((w.1.arFrob ℚ) x - (x : K)^q.val) < 1 := by
  have hm := FinPlace.arFrob_mod (w := w.1) (K := ℚ) rfl x
  rw [FinPlace.q_rat, FinPlace.p_restrict, w.2] at hm
  exact (w.1.abv_int_lt_one_iff _).mpr hm

lemma lift (x : K) :
    ∀ᶠ q in cofinite, ∀ w : AbovePrime K q,
      w.1.toPlace.abv ((w.1.arFrob ℚ) x - x ^ q.val) < 1 := by
  by_cases hx : x = 0
  · exact .of_forall fun q w => by simp [hx, q.property.ne_zero]
  obtain ⟨a, b, _, hd⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb : (b : K) ≠ 0 := by
    intro he
    apply hx
    rw [← hd]
    exact div_eq_zero_iff.mpr (Or.inr he)
  have e : x * (b : K) = a := (eq_div_iff hb).mp hd.symm
  have huv : ∀ᶠ q in cofinite, ∀ g : K.G, ∀ w : AbovePrime K q, w.1.toPlace.abv (g x) = 1 :=
    eventually_all.mpr fun g => almost_unit ((map_ne_zero g).mpr hx)
  filter_upwards [huv, almost_unit hb] with q hu hv w
  let g := w.1.arFrob ℚ
  have h : (b : K)^q.val * (g x - x^q.val) =
      (g a - (a : K)^q.val) + (-(g b - (b : K)^q.val)) * g x := by
    rw [← e, mul_pow, map_mul]
    ring
  have h' := w.1.isNonarchimedean (g a - (a : K)^q.val)
    ((-(g b - (b : K)^q.val)) * g x)
  rw [← h, map_mul, map_pow, hv w, one_pow, one_mul, map_mul, hu g w, mul_one,
    AbsoluteValue.map_neg] at h'
  exact h'.trans_lt (max_lt (lift_int ..) (lift_int ..))


lemma detect (x : K) :
    ∀ᶠ q in cofinite, ∀ w : AbovePrime K q,
      w.1.toPlace.abv (x - x^q.val) < 1 → (w.1.arFrob ℚ) x = x := by
  have sep : ∀ᶠ q in cofinite, ∀ g : K.G, ∀ w : AbovePrime K q,
      w.1.toPlace.abv (g x - x) < 1 → g x = x :=
    eventually_all.mpr fun g => by
      by_cases h : g x = x
      · exact .of_forall fun _ _ _ => h
      filter_upwards [almost_unit (sub_ne_zero.mpr h)] with q hq w he
      exact (he.ne (hq w)).elim
  filter_upwards [sep, lift x] with q hs hl w hw
  apply hs _ w
  rw [← sub_add_sub_cancel _ (x^q.val)]
  refine (w.1.isNonarchimedean ..).trans_lt (max_lt (hl w) ?_)
  simpa only [← neg_sub x, AbsoluteValue.map_neg] using hw

abbrev orb (x : K) := MulAction.orbit K.G x

lemma orb_finite (x : K) : Finite (orb x) := (Set.finite_range _).to_subtype

lemma lift_orb (x : K) (y : orb x) : K.emb y ∈ conjugates (K.emb x) := by
  rcases y with ⟨_, g, rfl⟩
  obtain ⟨g, rfl⟩ := K.surjective_proj g
  exact ⟨g, (K.emb_proj _ _).symm⟩

def lifted (x : K) : orb x ≃ conjugates (K.emb x) :=
  Equiv.ofBijective (fun y => ⟨K.emb y, lift_orb x y⟩)
    ⟨fun _ _ h => Subtype.ext (K.emb.injective (Subtype.mk.inj h)), by
      rintro ⟨_, g, rfl⟩
      exact ⟨⟨_, K.proj g, rfl⟩, Subtype.ext (K.emb_proj g x)⟩⟩

lemma orb_card (x : K) : Nat.card (orb x) = Nat.card (conjugates (K.emb x)) :=
  Nat.card_congr (lifted x)


variable {q : Nat.Primes}

lemma transit (v w : AbovePrime K q) : ∃ g : K.G, g • v.1 = w.1 :=
  FinPlace.exists_smul_eq (by rw [FinPlace.restrict_rat, FinPlace.restrict_rat, v.2, w.2])

lemma p_smul (g : K.G) (v : AbovePrime K q) : (g • v.1).p = q := by
  rw [FinPlace.smul_def, FinPlace.p_restrict, v.2]

def shift (g : K.G) : Equiv.Perm (AbovePrime K q) where
  toFun v := ⟨g • v.1, p_smul ..⟩
  invFun v := ⟨g⁻¹ • v.1, p_smul ..⟩
  left_inv v := Subtype.ext (inv_smul_smul g v.1)
  right_inv v := Subtype.ext (smul_inv_smul g v.1)

def ab (v : AbovePrime K q) := v.1.toPlace.abv

lemma ab_shift (g : K.G) (v : AbovePrime K q) (x : K) :
    ab (shift g v) x = ab v (g.symm x) :=
  Place.abv_smul g v.1.toPlace x


lemma sizes_le (x : K) (q : Nat.Primes) :
    sizes K x q ≤ Nat.card (conjugates (K.emb x)) := by
  let := orb_finite x
  rw [← orb_card]
  obtain ⟨v, hv⟩ := FinPlace.p_surjective (K := K) q
  let w : AbovePrime K q := ⟨v,hv⟩
  have hs : Set.range (fun t : AbovePrime K q => ab t x) ⊆
      Set.range (fun y : orb x => ab w y) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨g, hg⟩ := transit w t
    have : shift g w = t := Subtype.ext hg
    change ab t x ∈ _
    rw [← this, ab_shift]
    exact ⟨⟨_, g⁻¹, rfl⟩, rfl⟩
  apply (Set.ncard_le_ncard hs (Set.finite_range _)).trans
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective

def ok (v : AbovePrime K q) (x : K) : ℝ :=
  if ab v (x - x^q.val) < 1 then 1 else 0

lemma ok_shift (g : K.G) (v : AbovePrime K q) (x : K) :
    ok (shift g v) x = ok v (g.symm x) := by
  rw [ok, ok, ab_shift, map_sub, map_pow]

def mass (q : Nat.Primes) (x : K) : ℝ :=
  ∑ v : AbovePrime K q, v.1.toPlace.weight * ok v x


lemma mass_orb (x : K) (y : orb x) : mass q x = mass q (y : K) := by
  obtain ⟨_, g, rfl⟩ := y
  apply Fintype.sum_equiv (shift g)
  intro v
  rw [ok_shift, FinPlace.weight_eq_of_p_eq ((shift g v).2.trans v.2.symm)]
  rw [show g.symm (⟨g • x,g,rfl⟩ : orb x) = x from g.symm_apply_apply _]

lemma ok_orb (v w : AbovePrime K q) (x : K) [Fintype (orb x)] :
    ∑ y : orb x, ok v y = ∑ y : orb x, ok w y := by
  obtain ⟨g, hg⟩ := transit w v
  have : shift g w = v := Subtype.ext hg
  apply Fintype.sum_equiv (MulAction.toPerm g⁻¹)
  intro y
  rw [← this, ok_shift]
  rfl


lemma average (w : AbovePrime K q) (x : K) [Fintype (orb x)] :
    mass q x * Nat.card (conjugates (K.emb x)) = ∑ y : orb x, ok w y := by
  calc
    _ = ∑ _y : orb x, mass q x := by rw [← orb_card]; simp [Nat.card_eq_fintype_card, mul_comm]
    _ = ∑ y : orb x, mass q y.val := by
      refine Finset.sum_congr rfl fun y _ => ?_
      exact mass_orb (q := q) x y
    _ = ∑ v : AbovePrime K q, v.1.toPlace.weight * ∑ y : orb x, ok w y := by
      unfold mass
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun v _ => by rw [← Finset.mul_sum, ok_orb v w x])
    _ = _ := by rw [← Finset.sum_mul, FinPlace.sum_weight_abovePrime, one_mul]

lemma fixed (x : K) : ∀ᶠ q in cofinite,
    ∀ (w : AbovePrime K q) (g : AbsGal ℚ), K.proj g = w.1.arFrob ℚ →
    mass q x * Nat.card (conjugates (K.emb x)) ≤
      Nat.card {z : conjugates (K.emb x) // g • z = z} := by
  classical
  let := orb_finite x
  let := Fintype.ofFinite (orb x)
  let := Fintype.ofEquiv _ (lifted x)
  filter_upwards [eventually_all.mpr (fun y : orb x => detect y.val)] with q h w g hg
  rw [average w, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter, Nat.cast_sum, ← (lifted x).sum_comp]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [ok]
  split
  · rename_i hy
    have e : g • lifted x y = lifted x y := by
      apply Subtype.ext
      change g (K.emb y.val) = K.emb y.val
      rw [← K.emb_proj, hg, h y w hy]
    simp [e]
  · exact Nat.cast_nonneg _

lemma point_of_mass {x : K} {r : Nat.Primes} {σ : Set Nat.Primes} {m : ℕ}
    (hs : m ≤ sizes K x r) (hm : ∀ᶠ q in cofinite, q ∈ σ → 0.98 ≤ mass q x) :
    Point m r σ := by
  refine ⟨K, x, hs, hs.trans (sizes_le x r), ?_⟩
  filter_upwards [hm, fixed x] with q h h' hq w g hg
  exact (mul_le_mul_of_nonneg_right (h hq) (Nat.cast_nonneg _)).trans (h' w g hg)

end PointCount

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
