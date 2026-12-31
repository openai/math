module

public import OAI.NumberTheory.Langlands.TraceSpectra
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Matching algebraic multisets

API for `SameRoots` and `RootsOver`: uniqueness, counts, multiset operations,
criterion via coefficients.
-/

public section

namespace OAI.NumberTheory.Langlands

open Polynomial

variable {k l m : Type} [Field k] [Field l] [Field m]
variable {ι : AlgClosure ℚ →+* k} {ι' : AlgClosure ℚ →+* l} {ι'' : AlgClosure ℚ →+* m}
variable {E E' : IntermediateField ℚ (AlgClosure ℚ)}
variable {s s' : Multiset k} {t t' : Multiset l} {u : Multiset m}

lemma isAlgebraic_emb [CharZero k] (ι : AlgClosure ℚ →+* k) (x : AlgClosure ℚ) :
    IsAlgebraic ℚ (ι x) :=
  (Algebra.IsAlgebraic.isAlgebraic x).algHom ι.toRatAlgHom

lemma range_emb_iff [CharZero k] (ι : AlgClosure ℚ →+* k) (x : k) :
    x ∈ Set.range ι ↔ IsAlgebraic ℚ x := by
  refine ⟨?_, fun h => h.isIntegral.mem_range_algHom_of_minpoly_splits
    (IsAlgClosed.splits _) ι.toRatAlgHom⟩
  rintro ⟨y, rfl⟩; exact isAlgebraic_emb ..

lemma emb_multiset [CharZero k] (ι : AlgClosure ℚ →+* k) (hs : ∀ x ∈ s, IsAlgebraic ℚ x) :
    ∃ v : Multiset (AlgClosure ℚ), v.map ι = s := by
  induction s using Multiset.induction with
  | empty => exact ⟨0, rfl⟩
  | cons x s ih =>
    obtain ⟨y, rfl⟩ := (range_emb_iff ι x).mpr (hs x (by simp))
    obtain ⟨v, rfl⟩ := ih fun z hz => hs z (by simp [hz])
    exact ⟨y ::ₘ v, Multiset.map_cons ..⟩

/-- Fixed-field criterion via embeddings out of the algebraic closure. -/
lemma mem_of_fixed_emb (ι : AlgClosure ℚ →+* k) {x : AlgClosure ℚ}
    (h : ∀ j : AlgClosure ℚ →+* k, (∀ y ∈ E, j y = ι y) → j x = ι x) : x ∈ E := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
  intro g hg
  apply ι.injective
  exact h (ι.comp g.toRingEquiv.toRingHom) fun y hy =>
    congrArg ι ((IntermediateField.mem_fixingSubgroup_iff ..).mp hg y hy)

namespace SameRoots

open Extensions

lemma refl [CharZero k] (hs : ∀ x ∈ s, IsAlgebraic ℚ x) : SameRoots ι ι s s :=
  let ⟨u, h⟩ := emb_multiset ι hs
  ⟨u, h, h⟩

lemma eq (h : SameRoots ι ι s s') : s = s' :=
  let ⟨_, h, h'⟩ := h
  h.symm.trans h'

lemma symm (h : SameRoots ι ι' s t) : SameRoots ι' ι t s :=
  let ⟨u, hs, ht⟩ := h
  ⟨u, ht, hs⟩

lemma map_eq (h : SameRoots ι ι' s t) {v : Multiset (AlgClosure ℚ)} (hv : v.map ι = s) :
    v.map ι' = t := by
  obtain ⟨_, hu, rfl⟩ := h
  rw [Multiset.map_injective ι.injective (hv.trans hu.symm)]

lemma trans (h : SameRoots ι ι' s t) (h' : SameRoots ι' ι'' t u) : SameRoots ι ι'' s u :=
  let ⟨v, hs, ht⟩ := h
  ⟨v, hs, h'.map_eq ht⟩

lemma algebraic [CharZero k] (h : SameRoots ι ι' s t) : ∀ x ∈ s, IsAlgebraic ℚ x := by
  obtain ⟨_, rfl, -⟩ := h
  intro x hx
  obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx
  exact isAlgebraic_emb ..

lemma card (h : SameRoots ι ι' s t) : s.card = t.card := by
  obtain ⟨_, rfl, rfl⟩ := h; simp

lemma mem_iff (h : SameRoots ι ι' s t) (x : AlgClosure ℚ) : ι x ∈ s ↔ ι' x ∈ t := by
  obtain ⟨_, rfl, rfl⟩ := h; simp [ι.injective.eq_iff, ι'.injective.eq_iff]

/-- Transfer a root condition. -/
lemma transfer (h : SameRoots ι ι' s t) {P : k → Prop} {Q : l → Prop}
    (hp : ∀ x ∈ s, P x) (hpq : ∀ x, P (ι x) → Q (ι' x)) : ∀ x ∈ t, Q x := by
  obtain ⟨_, rfl, rfl⟩ := h
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  exact hpq _ (hp _ (Multiset.mem_map.mpr ⟨_, hy, rfl⟩))

lemma count [DecidableEq k] [DecidableEq l] (h : SameRoots ι ι' s t) (x : AlgClosure ℚ) :
    s.count (ι x) = t.count (ι' x) := by
  classical
  obtain ⟨_, rfl, rfl⟩ := h
  rw [Multiset.count_map_eq_count' _ _ ι.injective, Multiset.count_map_eq_count' _ _ ι'.injective]

lemma of_count_le [CharZero k] [DecidableEq k] [DecidableEq l]
    (ha : ∀ x ∈ s, IsAlgebraic ℚ x) (hc : t.card ≤ s.card)
    (h : ∀ x, s.count (ι x) ≤ t.count (ι' x)) : SameRoots ι ι' s t := by
  classical
  obtain ⟨v, rfl⟩ := emb_multiset ι ha
  refine ⟨v, rfl, Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr ?_) (by simpa using hc)⟩
  intro y
  by_cases hy : y ∈ v.map ι'
  · obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hy
    exact ((show SameRoots ι' ι (v.map ι') (v.map ι) from ⟨v, rfl, rfl⟩).count x).trans_le (h x)
  · simp [Multiset.count_eq_zero.mpr hy]

lemma of_count [CharZero k] [CharZero l] [DecidableEq k] [DecidableEq l]
    (ha : ∀ x ∈ s, IsAlgebraic ℚ x) (hb : ∀ x ∈ t, IsAlgebraic ℚ x)
    (h : ∀ x, s.count (ι x) = t.count (ι' x)) : SameRoots ι ι' s t := by
  rcases le_total t.card s.card with hc|hc
  · exact of_count_le ha hc (fun x => (h x).le)
  · exact (of_count_le hb hc (fun x => (h x).ge)).symm

lemma sum (h : SameRoots ι ι' s t) : ∃ x, s.sum = ι x ∧ t.sum = ι' x := by
  obtain ⟨v, rfl, rfl⟩ := h
  exact ⟨v.sum, (map_multiset_sum ..).symm, (map_multiset_sum ..).symm⟩

lemma prod (h : SameRoots ι ι' s t) : ∃ x, s.prod = ι x ∧ t.prod = ι' x := by
  obtain ⟨v, rfl, rfl⟩ := h
  exact ⟨v.prod, (map_multiset_prod ..).symm, (map_multiset_prod ..).symm⟩

lemma zero : SameRoots ι ι' 0 0 := ⟨0, rfl, rfl⟩

lemma singleton (x : AlgClosure ℚ) : SameRoots ι ι' {ι x} {ι' x} :=
  ⟨{x}, Multiset.map_singleton .., Multiset.map_singleton ..⟩

lemma add (h : SameRoots ι ι' s t) (h' : SameRoots ι ι' s' t') :
    SameRoots ι ι' (s + s') (t + t') := by
  obtain ⟨v, rfl, rfl⟩ := h
  obtain ⟨w, rfl, rfl⟩ := h'
  exact ⟨v + w, Multiset.map_add .., Multiset.map_add ..⟩

lemma tensor (h : SameRoots ι ι' s t) (h' : SameRoots ι ι' s' t') :
    SameRoots ι ι' (s.tensor s') (t.tensor t') := by
  obtain ⟨v, rfl, rfl⟩ := h
  obtain ⟨w, rfl, rfl⟩ := h'
  exact ⟨v.tensor w, Multiset.map_tensor _ _ _ (map_mul _), Multiset.map_tensor _ _ _ (map_mul _)⟩

lemma map (h : SameRoots ι ι' s t) (f : AlgClosure ℚ → AlgClosure ℚ) {g : k → k} {g' : l → l}
    (h₁ : ∀ x, ι (f x) = g (ι x)) (h₂ : ∀ x, ι' (f x) = g' (ι' x)) :
    SameRoots ι ι' (s.map g) (t.map g') := by
  obtain ⟨v, rfl, rfl⟩ := h
  exact ⟨v.map f, by simp [h₁], by simp [h₂]⟩

lemma inv (h : SameRoots ι ι' s t) : SameRoots ι ι' (s.map (·⁻¹)) (t.map (·⁻¹)) :=
  h.map (·⁻¹) (map_inv₀ _) (map_inv₀ _)

lemma scale (h : SameRoots ι ι' s t) (x : AlgClosure ℚ) :
    SameRoots ι ι' (s.map (ι x * ·)) (t.map (ι' x * ·)) :=
  h.map (x * ·) (map_mul _ _) (map_mul _ _)

lemma pow (h : SameRoots ι ι' s t) (n : ℕ) :
    SameRoots ι ι' (s.map (· ^ n)) (t.map (· ^ n)) :=
  h.map (· ^ n) (fun _ => map_pow ..) (fun _ => map_pow ..)

end SameRoots

lemma RootsOver.mono (h : RootsOver ι E s) (hle : E ≤ E') : RootsOver ι E' s :=
  fun j hj => h j (fun x hx => hj x (hle hx))

lemma RootsOver.self (h : RootsOver ι E s) : SameRoots ι ι s s :=
  h _ (fun _ _ => rfl)

/-! ### Polynomial criteria -/

variable {p : k[X]} {q : l[X]}

lemma SameRoots.of_map (r : (AlgClosure ℚ)[X]) :
    SameRoots ι ι' (r.map ι).roots (r.map ι').roots :=
  ⟨r.roots, ((IsAlgClosed.splits r).roots_map _).symm, ((IsAlgClosed.splits r).roots_map _).symm⟩

private lemma poly_eq {v : Multiset (AlgClosure ℚ)} (hp : p.Monic) (sp : p.Splits)
    (hv : v.map ι = p.roots) :
    ((v.map (X - C ·)).prod).map ι = p := by
  refine Eq.trans ?_ (sp.eq_prod_roots_of_monic hp).symm
  rw [← hv, ← coe_mapRingHom, map_multiset_prod]
  simp

lemma SameRoots.polynomial (h : SameRoots ι ι' p.roots q.roots)
    (hp : p.Monic) (hq : q.Monic) (sp : p.Splits) (sq : q.Splits) :
    ∃ r : (AlgClosure ℚ)[X], r.map ι = p ∧ r.map ι' = q :=
  let ⟨_, hs, ht⟩ := h
  ⟨_, poly_eq hp sp hs, poly_eq hq sq ht⟩

lemma sameRoots_iff_coeff (hp : p.Monic) (hq : q.Monic) (sp : p.Splits) (sq : q.Splits) :
    SameRoots ι ι' p.roots q.roots ↔ ∀ n, ∃ x, p.coeff n = ι x ∧ q.coeff n = ι' x := by
  constructor
  · intro h n
    obtain ⟨r, rfl, rfl⟩ := h.polynomial hp hq sp sq
    exact ⟨r.coeff n, coeff_map .., coeff_map ..⟩
  · intro h
    have hr : p ∈ lifts ι := p.lifts_iff_coeff_lifts.mpr (fun n =>
      let ⟨_, heq, _⟩ := h n
      ⟨_, heq.symm⟩)
    obtain ⟨r, rfl⟩ := p.mem_lifts.mp hr
    have : q = r.map ι' := by
      ext n
      obtain ⟨x, h₁, h₂⟩ := h n
      rw [coeff_map] at h₁
      rw [coeff_map, h₂, ι.injective h₁]
    rw [this]
    exact SameRoots.of_map r

lemma rootsOver_iff_coeff (hp : p.Monic) (sp : p.Splits) :
    RootsOver ι E p.roots ↔ ∀ n, ∃ x ∈ E, p.coeff n = ι x := by
  constructor
  · intro h n
    obtain ⟨x, hx, -⟩ := (sameRoots_iff_coeff hp hp sp sp).mp h.self n
    refine ⟨x, mem_of_fixed_emb ι ?_, hx⟩
    intro j hj
    obtain ⟨y, hy, h'⟩ := (sameRoots_iff_coeff hp hp sp sp).mp (h j hj) n
    rw [ι.injective (hx.symm.trans hy), ← h', ← hy]
  · intro h j hj
    apply (sameRoots_iff_coeff hp hp sp sp).mpr
    intro n
    obtain ⟨x, hx, h'⟩ := h n
    exact ⟨x, h', h'.trans (hj x hx).symm⟩

lemma RootsOver.coeff_integral (h : RootsOver ι E p.roots) (hp : p.Monic) (sp : p.Splits)
    (hi : ∀ x ∈ p.roots, IsIntegral ℤ x) (n : ℕ) :
    ∃ x ∈ E, IsIntegral ℤ x ∧ p.coeff n = ι x := by
  obtain ⟨x, hx, h'⟩ := (rootsOver_iff_coeff hp sp).mp h n
  refine ⟨x, hx, (isIntegral_algHom_iff ι.toIntAlgHom ι.injective).mp ?_, h'⟩
  change IsIntegral ℤ (ι x)
  rw [← h']
  apply p.isIntegral_coeff_of_factors (by rw [hp.leadingCoeff]; exact isIntegral_one) sp
  exact fun x hx => hi x ((mem_roots hp.ne_zero).mpr hx)

/-! ### Transfer of rationality -/

lemma exists_gal_emb (ι j : AlgClosure ℚ →+* k) :
    ∃ g : AlgClosure ℚ ≃+* AlgClosure ℚ, ι.comp g.toRingHom = j := by
  have : CharZero k := ⟨fun _ _ h => Nat.cast_injective (R := AlgClosure ℚ)
    (ι.injective (by simpa using h))⟩
  let := ι.toAlgebra
  obtain ⟨g, hg⟩ := (Normal.algHomEquivAut ..).symm.surjective j.toRatAlgHom
  exact ⟨g.toRingEquiv, congrArg AlgHom.toRingHom hg⟩

lemma SameRoots.comp (h : SameRoots ι ι' s t) (g : AlgClosure ℚ ≃+* AlgClosure ℚ) :
    SameRoots (ι.comp g.toRingHom) (ι'.comp g.toRingHom) s t := by
  obtain ⟨v, rfl, rfl⟩ := h
  exact ⟨v.map g.symm, by simp, by simp⟩

lemma RootsOver.transfer (h : RootsOver ι E s) (st : SameRoots ι ι' s t) : RootsOver ι' E t := by
  intro j hj
  obtain ⟨g, rfl⟩ := exists_gal_emb ι' j
  exact st.symm.trans ((h (ι.comp g.toRingHom)
    (fun x hx => congrArg ι (show g x = x from ι'.injective (hj x hx)))).trans (st.comp g))

end OAI.NumberTheory.Langlands
