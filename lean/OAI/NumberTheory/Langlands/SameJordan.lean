module

public import OAI.NumberTheory.Langlands.TraceSpectra
public import OAI.NumberTheory.Langlands.Jordan.SemisimpleAt
import OAI.NumberTheory.Langlands.Jordan.NullityOp
import OAI.NumberTheory.Langlands.SameRoots

/-!
# Matching Jordan data
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Module Jordan

variable {k l m : Type} [Field k] [Field l] [Field m]
variable {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
variable {W : Type} [AddCommGroup W] [Module l W] [FiniteDimensional l W]
variable {U : Type} [AddCommGroup U] [Module m U] [FiniteDimensional m U]
variable {V' : Type} [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']
variable {W' : Type} [AddCommGroup W'] [Module l W'] [FiniteDimensional l W']
variable {ι : AlgClosure ℚ →+* k} {ι' : AlgClosure ℚ →+* l} {ι'' : AlgClosure ℚ →+* m}
variable {A : End k V} {B : End l W} {C : End m U} {A' : End k V'} {B' : End l W'}
variable {E E' : IntermediateField ℚ (AlgClosure ℚ)}

namespace SameJordan

lemma refl [CharZero k] (h : ∀ x ∈ A.charpoly.roots, IsAlgebraic ℚ x) :
    SameJordan ι ι A A :=
  ⟨.refl h, fun _ _ => rfl⟩

lemma symm (h : SameJordan ι ι' A B) : SameJordan ι' ι B A :=
  ⟨h.roots.symm, fun x n => (h.nullity x n).symm⟩

lemma trans (h : SameJordan ι ι' A B) (h' : SameJordan ι' ι'' B C) :
    SameJordan ι ι'' A C :=
  ⟨h.roots.trans h'.roots, fun x n => (h.nullity x n).trans (h'.nullity x n)⟩

lemma count (h : SameJordan ι ι' A B) (x : AlgClosure ℚ) (n : ℕ) :
    Jordan.count A (ι x) n = Jordan.count B (ι' x) n := by
  simp only [Jordan.count, h.nullity]

lemma comp (h : SameJordan ι ι' A B) (g : AlgClosure ℚ ≃+* AlgClosure ℚ) :
    SameJordan (ι.comp g.toRingHom) (ι'.comp g.toRingHom) A B :=
  ⟨h.roots.comp g, fun x n => h.nullity (g x) n⟩

lemma of_nullity [CharZero k] [CharZero l]
    (ha : ∀ x ∈ A.charpoly.roots, IsAlgebraic ℚ x)
    (hb : ∀ x ∈ B.charpoly.roots, IsAlgebraic ℚ x)
    (h : ∀ x n, Jordan.nullity A (ι x) n = Jordan.nullity B (ι' x) n) :
    SameJordan ι ι' A B := by
  classical
  refine ⟨.of_count ha hb fun x => ?_, h⟩
  rw [← nullity_eq_count_roots _ _ (le_max_left _ (finrank l W)), h,
    nullity_eq_count_roots _ _ (le_max_right _ _)]

private lemma card [IsAlgClosed k] (A : End k V) :
    A.charpoly.roots.card = finrank k V := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, A.charpoly_natDegree]

lemma dim [IsAlgClosed k] [IsAlgClosed l] (h : SameJordan ι ι' A B) :
    finrank k V = finrank l W := by
  simpa only [card] using h.roots.card

lemma of_nullity_dim [CharZero k] [IsAlgClosed k] [IsAlgClosed l]
    (ha : ∀ x ∈ A.charpoly.roots, IsAlgebraic ℚ x) (hd : finrank k V = finrank l W)
    (h : ∀ x n, Jordan.nullity A (ι x) n = Jordan.nullity B (ι' x) n) :
    SameJordan ι ι' A B := by
  classical
  refine ⟨.of_count_le ha (by rw [card, card, hd]) fun x => ?_, h⟩
  rw [← nullity_eq_count_roots _ _ hd.le, h, nullity_eq_count_roots _ _ le_rfl]

lemma congr_left (h : SameJordan ι ι' A B)
    (e : V ≃ₗ[k] V') (he : Function.Semiconj e A A') : SameJordan ι ι' A' B := by
  classical
  have hr : A.charpoly.roots = A'.charpoly.roots := by
    ext x
    rw [← nullity_eq_count_roots _ _ e.finrank_eq.le, nullity_congr e he,
      nullity_eq_count_roots _ _ le_rfl]
  exact ⟨hr ▸ h.roots, fun x n => (nullity_congr e he _ _).symm.trans (h.nullity x n)⟩

lemma congr_right (h : SameJordan ι ι' A B)
    (e : W ≃ₗ[l] W') (he : Function.Semiconj e B B') : SameJordan ι ι' A B' :=
  (h.symm.congr_left e he).symm

private lemma roots_prodMap (A : End k V) (A' : End k V') :
    (A.prodMap A').charpoly.roots = A.charpoly.roots + A'.charpoly.roots := by
  classical
  ext x
  rw [Multiset.count_add, ← nullity_eq_count_roots _ _ le_rfl,
    nullity_prodMap, Module.finrank_prod, nullity_eq_count_roots _ _ le_self_add,
    nullity_eq_count_roots _ _ le_add_self]

lemma prodMap (h : SameJordan ι ι' A B) (h' : SameJordan ι ι' A' B') :
    SameJordan ι ι' (A.prodMap A') (B.prodMap B') := by
  constructor
  · rw [roots_prodMap, roots_prodMap]
    exact h.roots.add h'.roots
  · intro x n
    rw [nullity_prodMap, nullity_prodMap, h.nullity, h'.nullity]

private lemma roots_smul (A : End k V) {a : k} (ha : a ≠ 0) :
    (a • A).charpoly.roots = A.charpoly.roots.map (a * ·) := by
  classical
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, a * x = y := ⟨_, mul_inv_cancel_left₀ ha y⟩
  rw [Multiset.count_map_eq_count' _ _ (mul_right_injective₀ ha),
    ← nullity_eq_count_roots _ _ le_rfl, nullity_smul A ha,
    nullity_eq_count_roots _ _ le_rfl]

lemma smul (h : SameJordan ι ι' A B) {a : AlgClosure ℚ} (ha : a ≠ 0) :
    SameJordan ι ι' (ι a • A) (ι' a • B) := by
  have h₁ : ι a ≠ 0 := (map_ne_zero ι).mpr ha
  have h₂ : ι' a ≠ 0 := (map_ne_zero ι').mpr ha
  constructor
  · rw [roots_smul _ h₁, roots_smul _ h₂]
    exact h.roots.scale _
  · intro y n
    obtain ⟨x, rfl⟩ : ∃ x, a * x = y := ⟨_, mul_inv_cancel_left₀ ha y⟩
    rw [map_mul, map_mul, nullity_smul A h₁, nullity_smul B h₂, h.nullity]

lemma nullity_eq (h : SameJordan ι ι A A') (x : k) (n : ℕ) :
    Jordan.nullity A x n = Jordan.nullity A' x n := by
  by_cases hx : x ∈ A.charpoly.roots
  · obtain ⟨_, e, _⟩ := h.roots
    rw [← e] at hx
    obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx
    exact h.nullity _ _
  · rw [nullity_of_notMem A x hx, nullity_of_notMem A' x (h.roots.eq ▸ hx)]

lemma semisimpleAt_iff (h : SameJordan ι ι' A B) (x : AlgClosure ℚ) :
    SemisimpleAt A (ι x) ↔ SemisimpleAt B (ι' x) := by
  simp only [semisimpleAt_iff_nullity, h.nullity]

private lemma semisimple (h : SameJordan ι ι' A B) (ha : ∀ x, SemisimpleAt A x) (x : l) :
    SemisimpleAt B x := by
  by_cases hx : x ∈ B.charpoly.roots
  · obtain ⟨_, _, e⟩ := h.roots
    rw [← e] at hx
    obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (h.semisimpleAt_iff _).mp (ha _)
  · exact semisimpleAt_of_notMem B x hx

lemma forall_semisimpleAt_iff (h : SameJordan ι ι' A B) :
    (∀ x, SemisimpleAt A x) ↔ ∀ x, SemisimpleAt B x :=
  ⟨h.semisimple, h.symm.semisimple⟩

end SameJordan

namespace JordanOver

lemma mono (h : JordanOver ι E A) (he : E ≤ E') : JordanOver ι E' A :=
  fun _ hj => h _ fun _ hx => hj _ (he hx)

lemma roots (h : JordanOver ι E A) : RootsOver ι E A.charpoly.roots :=
  fun _ hj => (h _ hj).roots

lemma self (h : JordanOver ι E A) : SameJordan ι ι A A :=
  h _ fun _ _ => rfl

lemma congr (h : JordanOver ι E A) (e : V ≃ₗ[k] V') (he : Function.Semiconj e A A') :
    JordanOver ι E A' :=
  fun _ hj => ((h _ hj).congr_left e he).congr_right e he

lemma prodMap (h : JordanOver ι E A) (h' : JordanOver ι E A') :
    JordanOver ι E (A.prodMap A') :=
  fun _ hj => (h _ hj).prodMap (h' _ hj)

lemma smul (h : JordanOver ι E A) {a : AlgClosure ℚ} (ha : a ≠ 0) (he : a ∈ E) :
    JordanOver ι E (ι a • A) := by
  intro _ hj
  simpa only [hj _ he] using (h _ hj).smul ha

lemma transfer (h : JordanOver ι E A) (hab : SameJordan ι ι' A B) : JordanOver ι' E B := by
  intro j hj
  obtain ⟨g, rfl⟩ := exists_gal_emb ι' j
  exact hab.symm.trans ((h (ι.comp g.toRingHom)
    (fun x hx => congrArg ι (show g x = x from ι'.injective (hj x hx)))).trans (hab.comp g))

end JordanOver

end OAI.NumberTheory.Langlands
