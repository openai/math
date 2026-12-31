module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Term
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Normal
import Mathlib.GroupTheory.DivisibleHull
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Finite certificate for a valuative comparison

If at all valued field tests, x ≤ max Y (in value), then with Z ⊇ Y,x we have
x^(n+1) ∈ Y Z^n for some n. This controls inequalities between tropical
terms and will give order reflection along injections and continuity with
respect to filtered colimits.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop

variable {k R F : Type} [Field k] [CommRing R] [Field F] [Algebra k R] [Algebra k F]


lemma test_of_valuation (pt : R →ₐ[k] F) {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (h : ∀ a : k, v (algebraMap k F a) ≤ 1) :
    ∃ t : Test k R, ∀ x y : R, v (pt x) < v (pt y) → t.val x < t.val y := by
  let G := DivisibleHull (Additive Γˣ)
  let f : Γˣ →* Multiplicative G :=
    (DivisibleHull.coeAddMonoidHom (Additive Γˣ)).toMultiplicative
  have hf : StrictMono f :=
    (DivisibleHull.coeOrderAddMonoidHom (Additive Γˣ)).monotone'.strictMono_of_injective
      DivisibleHull.coe_injective
  let e : Γ →*₀ WithZero (Multiplicative G) :=
    (WithZero.map' f).comp WithZero.withZeroUnitsEquiv.symm.toMonoidWithZeroHom
  have he : StrictMono e := (WithZero.map'_strictMono hf).comp (by
    intro a b hab
    change WithZero.withZeroUnitsEquiv.symm a < WithZero.withZeroUnitsEquiv.symm b
    apply WithZero.withZeroUnitsEquiv_strictMono.lt_iff_lt.mp
    rwa [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply])
  refine ⟨⟨F, pt, G, v.map e he.monotone, ?_⟩, fun _ _ hxy => he hxy⟩
  constructor
  intro a ha
  have ha' : v (algebraMap k F a) = 1 :=
    le_antisymm (h _) <| calc
      _ = v (algebraMap k F a) * v (algebraMap k F a⁻¹) := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
      _ ≤ _ := mul_le_of_le_one_right' (h _)
  change e (v _) = 1
  rw [ha', map_one]


lemma test_of_submodule (pt : R →ₐ[k] F) (M : Submodule k F)
    (hm : M * M ≤ M) (h1 : 1 ∉ M) :
    ∃ t : Test k R, ∀ x y : R, pt y ≠ 0 → pt x / pt y ∈ M → t.val x < t.val y := by
  have hm' : (1 ⊔ M) * M ≤ M := by
    rw [Submodule.sup_mul, one_mul]
    exact sup_le le_rfl hm
  let A := (1 ⊔ M).toSubalgebra (Submodule.one_le.mp le_sup_left) (by
    have h : (1 ⊔ M) * (1 ⊔ M) ≤ 1 ⊔ M := by
      rw [Submodule.mul_sup, mul_one]
      exact sup_le le_rfl (hm'.trans le_sup_right)
    exact fun x y hx hy => h (Submodule.mul_mem_mul hx hy))
  let I : Ideal A.toSubring := {
    carrier := {x | (x : F) ∈ M}
    zero_mem' := M.zero_mem
    add_mem' := fun hx hy => M.add_mem hx hy
    smul_mem' := fun x _ hy => hm' (Submodule.mul_mem_mul x.2 hy) }
  obtain ⟨V, hA, hI⟩ := I.image_subset_nonunits_valuationSubring
    (fun h => h1 (show 1 ∈ I by rw [h]; trivial))
  obtain ⟨t, ht⟩ := test_of_valuation pt V.valuation fun a =>
    (V.valuation_le_one_iff _).mpr (hA (A.algebraMap_mem _))
  refine ⟨t, fun x y hy hxy => ht x y ?_⟩
  rw [← div_lt_one₀ (by simpa [pos_iff_ne_zero] using hy), ← map_div₀]
  exact V.mem_nonunits_iff.mp (hI ⟨⟨_, (show M ≤ 1 ⊔ M from le_sup_right) hxy⟩, hxy, rfl⟩)


section Homogeneous

variable {x : R} {Y Z : Submodule k R} (hx : x ∈ Z) (hY : Y ≤ Z)

lemma mul_homogeneous {m n : ℕ} {a b : R} (ha : a ∈ Y * Z ^ m) (hb : b ∈ Z ^ n) :
    a * b ∈ Y * Z ^ (m+n) := by
  rw [pow_add, ← mul_assoc]
  exact Submodule.mul_mem_mul ha hb

include hY in
lemma homogeneous_le (n : ℕ) : Y * Z ^ n ≤ Z ^ (n+1) := by
  rw [pow_succ']
  exact mul_le_mul_left hY _

include hx hY in
lemma mul_diff {m n : ℕ} {a b : R} (ha : x^(m+1) - a ∈ Y * Z ^ m) (hb : x^(n+1) - b ∈ Y * Z ^ n) :
    x^(m+(n+1)+1) - a*b ∈ Y * Z ^ (m+(n+1)) := by
  have hb' : b ∈ Z ^ (n+1) :=
    (sub_sub_cancel (x^(n+1)) b) ▸
      Submodule.sub_mem _ (Submodule.pow_mem_pow _ hx _) (homogeneous_le hY n hb)
  rw [show m+(n+1)+1 = n+1+(m+1) by omega, pow_add x,
    show x^(n+1)*x^(m+1) - a*b =
      (x^(n+1)-b)*x^(m+1) + (x^(m+1)-a)*b by ring]
  refine Submodule.add_mem _ ?_ (mul_homogeneous ha hb')
  rw [show m+(n+1) = n+(m+1) by omega]
  exact mul_homogeneous hb (Submodule.pow_mem_pow _ hx _)


variable (pt : R →ₐ[k] F)

def frac (x : R) (Y Z : Submodule k R) (n : ℕ) (c : F) : Prop :=
  c * pt x ^ (n+1) ∈ (Y * Z ^ n).map pt.toLinearMap

include hx in
lemma frac_up {n : ℕ} {c : F} (hc : frac pt x Y Z n c) (m : ℕ) :
    frac pt x Y Z (n+m) c := by
  obtain ⟨a, ha, he : pt _ = _⟩ := hc
  refine ⟨a * x ^ m, mul_homogeneous ha (Submodule.pow_mem_pow _ hx _), ?_⟩
  change pt _ = _
  rw [map_mul, map_pow, he, mul_assoc, ← pow_add, add_right_comm]

include hx hY in
lemma test_of_avoid
    (h : ∀ n : ℕ, ∀ a ∈ Y * Z ^ n, pt a ≠ pt x ^ (n+1)) :
    ∃ t : Test k R, t.val x ≠ 0 ∧ ∀ y ∈ Y, t.val y < t.val x := by
  let M : Submodule k F := {
    carrier := {c | ∃ n, frac pt x Y Z n c}
    zero_mem' := ⟨0, by rw [frac, zero_mul]; exact Submodule.zero_mem _⟩
    add_mem' := by
      rintro c d ⟨m, hc⟩ ⟨n, hd⟩
      refine ⟨m+n, ?_⟩
      rw [frac, add_mul]
      refine Submodule.add_mem _ (frac_up hx pt hc _) ?_
      rw [add_comm m]
      exact frac_up hx pt hd _
    smul_mem' := by
      rintro a c ⟨m, hc⟩
      refine ⟨m, ?_⟩
      rw [frac, smul_mul_assoc]
      exact Submodule.smul_mem _ _ hc }

  have hm : M * M ≤ M := by
    rw [Submodule.mul_le]
    rintro c ⟨m, a, ha, hc : pt _ = _⟩ d ⟨n, b, hb, hd : pt _ = _⟩
    refine ⟨m+(n+1), a*b, mul_homogeneous ha (homogeneous_le hY n hb), ?_⟩
    change pt _ = _
    rw [map_mul, hc, hd, mul_mul_mul_comm, ← pow_add, add_right_comm m]
  have h1 : 1 ∉ M := by
    rintro ⟨n, a, ha, he : pt _ = _⟩
    exact h n a ha (he.trans (one_mul _))
  have hx' : pt x ≠ 0 := by
    simpa using (h 0 0 (Submodule.zero_mem _)).symm
  obtain ⟨t, ht⟩ := test_of_submodule pt M hm h1
  have hu (y : R) (hy : y ∈ Y) : t.val y < t.val x := by
    refine ht y x hx' ⟨0, y, by simpa, ?_⟩
    simp [hx']
  exact ⟨t, (by simpa [pos_iff_ne_zero] using hu 0 Y.zero_mem), hu⟩


include hx hY in
lemma homogeneous_or_test :
    (∃ n : ℕ, x ^ (n+1) ∈ Y * Z ^ n) ∨
      ∃ t : Test k R, t.val x ≠ 0 ∧ ∀ y ∈ Y, t.val y < t.val x := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  let S : Submonoid R := {
    carrier := {a | a = 1 ∨ ∃ n : ℕ, x ^ (n+1) - a ∈ Y * Z ^ n}
    one_mem' := .inl rfl
    mul_mem' := by
      rintro a b (rfl|⟨m, ha⟩) hb
      · rwa [one_mul]
      rcases hb with rfl|⟨n, hb⟩
      · exact .inr ⟨m, by rwa [mul_one]⟩
      exact .inr ⟨_, mul_diff hx hY ha hb⟩ }
  have hd : Disjoint (↑(⊥ : Ideal R) : Set R) S := by
    rw [Set.disjoint_left]
    rintro a (rfl : a = 0) (h'|⟨n, hn⟩)
    · exact h ⟨0, by rw [← mul_one (x^_), ← h', mul_zero]; exact Submodule.zero_mem _⟩
    · exact h ⟨n, by rwa [sub_zero] at hn⟩
  obtain ⟨p, hp, -, hd'⟩ := Ideal.exists_le_prime_disjoint ⊥ S hd
  let f := IsScalarTower.toAlgHom k R p.ResidueField
  refine test_of_avoid hx hY f fun n a ha he => ?_
  have he' : f (x ^ (n+1) - a) = 0 := by rw [map_sub, map_pow, he, sub_self]
  exact Set.disjoint_left.mp hd' (Ideal.algebraMap_residueField_eq_zero.mp he')
    (.inr ⟨n, by rwa [sub_sub_cancel]⟩)

end Homogeneous


def Red (Z Y : Submodule k R) := ∃ n : ℕ, Z ^ (n+1) ≤ Y * Z ^ n

lemma Red.trans {X Y Z : Submodule k R} (h : Red Z X) (i : Red X Y) (hx : X ≤ Z) :
    Red Z Y := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := i
  have hpow (l : ℕ) : Z ^ (l+n) ≤ X ^ l * Z ^ n := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [add_right_comm, pow_succ, pow_succ]
      apply (mul_le_mul_left ih _).trans
      rw [mul_assoc, ← pow_succ, mul_assoc]
      exact mul_le_mul_right hn _
  refine ⟨m+n, ?_⟩
  rw [add_right_comm]
  apply (hpow _).trans
  apply (mul_le_mul_left hm _).trans
  rw [mul_assoc, pow_add Z]
  exact mul_le_mul_right (mul_le_mul_left (pow_le_pow_left' hx _) _) _

lemma expand {X Z : Submodule k R} {x : R} (e : Z = k ∙ x ⊔ X) (n : ℕ) :
    Z ^ (n+1) ≤ k ∙ (x ^ (n+1)) ⊔ X * Z ^ n := by
  have hx : k ∙ x ≤ Z := by rw [e]; exact le_sup_left
  induction n with
  | zero => simpa using e.le
  | succ n ih =>
    rw [pow_succ' Z]
    conv_lhs => lhs; rw [e]
    rw [Submodule.sup_mul]
    refine sup_le ((mul_le_mul_right ih _).trans ?_) le_sup_right
    rw [Submodule.mul_sup, Submodule.span_mul_span]
    simp only [Set.singleton_mul_singleton, ← pow_succ']
    apply sup_le_sup le_rfl
    rw [pow_succ, ← mul_assoc X, mul_comm (k ∙ x)]
    exact mul_le_mul_right hx _


lemma reduction (Y : System k R) (s : Finset R)
    (h : ∀ x ∈ s, ∀ t : Test k R, t.val x ≤ WithZero.exp (eval t Y.term)) :
    Red (Submodule.span k (s : Set R) ⊔ Y.sub) Y.sub := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.coe_empty, Submodule.span_empty, bot_sup_eq]
    exact ⟨0, by simp⟩
  | @insert x s hx ih =>
    rw [Finset.coe_insert, Submodule.span_insert, sup_assoc]
    set X := Submodule.span k (s : Set R) ⊔ Y.sub
    apply Red.trans _ (ih (fun y hy => h y (Finset.mem_insert_of_mem hy))) le_sup_right
    have hx' : x ∈ k ∙ x ⊔ X := (Submodule.span_singleton_le_iff_mem ..).mp le_sup_left
    rcases homogeneous_or_test hx' le_sup_right with ⟨n, hn⟩ | ⟨t, -, ht⟩
    · exact ⟨n, (expand rfl n).trans (sup_le ((Submodule.span_singleton_le_iff_mem ..).mpr hn)
        le_rfl)⟩
    · obtain ⟨y, hy, he⟩ := Y.exists_max t
      exact False.elim <| (ht y ((show Y.sub ≤ X from le_sup_right) hy)).not_ge
        ((h x (Finset.mem_insert_self ..) t).trans he.ge)


namespace System

public theorem term_le_iff_reduction (X Y : System k R) :
    X.term ≤ Y.term ↔ ∃ n : ℕ, X * (X ⊔ Y) ^ n ≤ Y * (X ⊔ Y) ^ n := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := X.fg
    have h' : Red (X.sub ⊔ Y.sub) Y.sub := by
      rw [← hs]
      refine reduction Y s fun x hx t =>
        (X.val_le t ?_).trans (WithZero.exp_le_exp.mpr (le_iff.mp h t))
      rw [← hs]
      exact Submodule.subset_span hx
    obtain ⟨n, hn⟩ := h'
    rw [pow_succ'] at hn
    refine ⟨n, ?_⟩
    rw [le_def, sub_mul, sub_mul, sub_pow, sub_sup]
    exact (mul_le_mul_left le_sup_left _).trans hn
  · rintro ⟨n, hn⟩
    have := term_mono hn
    rwa [term_mul, term_mul, add_le_add_iff_right] at this

public theorem term_le_iff (X Y : System k R) :
    X.term ≤ Y.term ↔ ∃ Z, X * Z ≤ Y * Z := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := (term_le_iff_reduction ..).mp h
    exact ⟨_, hn⟩
  · rintro ⟨Z, hZ⟩
    have := term_mono hZ
    rwa [term_mul, term_mul, add_le_add_iff_right] at this

public lemma map_pow {S : Type} [CommRing S] [Algebra k S]
    (X : System k R) (f : R →ₐ[k] S) (n : ℕ) :
    (X ^ n).map f = X.map f ^ n := by
  apply sub_injective
  rw [sub_map, sub_pow, sub_pow, sub_map, Submodule.map_pow]

end System


lemma nsmul_nonpos {n : ℕ} (hn : n ≠ 0) (x : Trop k R) : n • x ≤ 0 ↔ x ≤ 0 := by
  simp_rw [le_iff, map_nsmul, map_zero, nsmul_nonpos_iff hn]

variable {S : Type} [CommRing S] [Algebra k S]

lemma scale_comparison (f : R →ₐ[k] S) {x y : Trop k R} {n : ℕ} {X Y : System k R}
    (hn : n ≠ 0) (e : n • (x - y) = X.term - Y.term) :
    map f x ≤ map f y ↔ ∃ m : ℕ,
      (X * (X ⊔ Y) ^ m).map f ≤ (Y * (X ⊔ Y) ^ m).map f := by
  rw [← sub_nonpos, ← map_sub, ← nsmul_nonpos hn, ← map_nsmul, e, map_sub, sub_nonpos,
    ← System.term_map, ← System.term_map, System.term_le_iff_reduction]
  simp_rw [System.map_mul, System.map_pow, System.map_sup]

lemma finite_system_comparison {f : R →ₐ[k] S} {X Y : System k R}
    (h : X.map f ≤ Y.map f) :
    ∃ s : Finset R, (∀ x ∈ s, f x = 0) ∧
      ∀ (T : Type) [CommRing T] [Algebra k T] (g : R →ₐ[k] T),
        (∀ x ∈ s, g x = 0) → X.map g ≤ Y.map g := by
  rw [System.le_def, System.sub_map, System.sub_map] at h
  obtain ⟨n, u, hu⟩ := X.exists_fin
  have ha (i : _) : ∃ y ∈ Y.sub, f y = f (u i) :=
    h ⟨_, by rw [← hu]; exact Submodule.subset_span (Set.mem_range_self i), rfl⟩

  choose y hy he using ha
  refine ⟨(Set.finite_range (fun i => y i - u i)).toFinset, ?_, ?_⟩
  · simpa [sub_eq_zero] using he
  intro T _ _ g hg
  rw [System.le_def, System.sub_map, System.sub_map, ← hu, Submodule.map_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  refine ⟨y i, hy i, ?_⟩
  exact sub_eq_zero.mp ((map_sub g ..).symm.trans
    (hg _ ((Set.Finite.mem_toFinset _).mpr (Set.mem_range_self i))))

public theorem finite_comparison {f : R →ₐ[k] S} {D E : Trop k R}
    (h : map f D ≤ map f E) :
    ∃ s : Finset R, (∀ x ∈ s, f x = 0) ∧
      ∀ (T : Type) [CommRing T] [Algebra k T] (g : R →ₐ[k] T),
        (∀ x ∈ s, g x = 0) → map g D ≤ map g E := by
  obtain ⟨n, hn, X, Y, e⟩ := exists_scaled (D-E)
  obtain ⟨m, hm⟩ := (scale_comparison f hn.ne' e).mp h
  obtain ⟨s, hs, hs'⟩ := finite_system_comparison hm
  exact ⟨s, hs, fun T _ _ g hg =>
    (scale_comparison g hn.ne' e).mpr ⟨m, hs' T g hg⟩⟩


public theorem finite_equality {f : R →ₐ[k] S} {D E : Trop k R}
    (h : map f D = map f E) :
    ∃ s : Finset R, (∀ x ∈ s, f x = 0) ∧
      ∀ (T : Type) [CommRing T] [Algebra k T] (g : R →ₐ[k] T),
        (∀ x ∈ s, g x = 0) → map g D = map g E := by
  classical
  obtain ⟨s, hs, hs'⟩ := finite_comparison h.le
  obtain ⟨t, ht, ht'⟩ := finite_comparison h.ge
  refine ⟨s ∪ t, fun x hx => (Finset.mem_union.mp hx).elim (hs x) (ht x), ?_⟩
  intro T _ _ g hg
  exact le_antisymm (hs' T g fun x hx => hg x (Finset.mem_union_left _ hx))
    (ht' T g fun x hx => hg x (Finset.mem_union_right _ hx))

public theorem map_le_map_iff {f : R →ₐ[k] S} (hf : Function.Injective f)
    {D E : Trop k R} : map f D ≤ map f E ↔ D ≤ E := by
  refine ⟨fun h => ?_, fun h => map_mono f h⟩
  obtain ⟨s, hs, hs'⟩ := finite_comparison h
  simpa only [map_id] using hs' R (AlgHom.id k R)
    (fun x hx => hf ((hs x hx).trans (map_zero f).symm))

public theorem map_injective {f : R →ₐ[k] S} (hf : Function.Injective f) :
    Function.Injective (map f) :=
  fun _ _ h => le_antisymm ((map_le_map_iff hf).mp h.le) ((map_le_map_iff hf).mp h.ge)

end OAI.NumberTheory.Langlands.FundamentalCurve.Trop

