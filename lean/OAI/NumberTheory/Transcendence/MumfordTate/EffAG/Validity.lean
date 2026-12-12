module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Affine
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Finsupp.Encodable

/-!
# Certificates for positive implication

We explain which *finite* certificates one can search for to check
implications between coherent formulas on local rings (and similarly on
algebraically closed fields).

By instantiating at the universal solution for each clause of the
hypothesis, we can work at a ring A under which we ask whether an
existential-positive statement holds in all local rings. We assume A
countable (as it will be for the application to computability).

Keep finitely many equations over A in infinitely many variables. We
have an immediate proof if the conclusion holds at the generic
solution or the equations force 0=1. Otherwise, apply some local-ring
axiom (e.g. for any x, invert x or 1-x). This branches; on each branch
extend by an equation using a fresh variable for an existential witness.
If there is no finite proof we can construct a branch giving a
countermodel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.PP

variable {A B : Type} [CommRing A] [CommRing B]

namespace Cert

/-- Requests. Given parameters x, we require one of two branches
(setting the corresponding polynomial to zero for some witness y).
In the local case, x₀ or 1-x₀ must have an inverse.
In the algebraically closed case, there are two axiom schemes:
x₀ is zero or invertible; monic polynomials of positive degree
have roots (both branches identical here). -/
def req (ac root : Bool) (n : ℕ) (x : Fin (n+1) → A) (y : A) (branch : Bool) : A :=
  if ac && root then y^(n+1) + ∑ i, x i * y^i.val
  else if branch then x 0 * y - 1
  else if ac then x 0
  else (1 - x 0) * y - 1

@[simp] lemma req_map (f : A →+* B) (ac root : Bool) (n : ℕ) (x : Fin (n+1) → A)
    (y : A) (branch : Bool) :
    f (req ac root n x y branch) = req ac root n (f ∘ x) (f y) branch := by
  simp [req, apply_ite f]

def Model (ac : Bool) (A : Type) [CommRing A] : Prop :=
  Nontrivial A ∧
  ∀ root n (x : Fin (n+1) → A), ∃ y b, req ac root n x y b = 0

lemma model_false_iff : Model false A ↔ IsLocalRing A := by
  constructor
  · rintro ⟨_, h⟩
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro x
    obtain ⟨y, b, e⟩ := h false 0 (fun _ => x)
    cases b
    · exact .inr (isUnit_iff_exists_inv.mpr ⟨y, sub_eq_zero.mp e⟩)
    · exact .inl (isUnit_iff_exists_inv.mpr ⟨y, sub_eq_zero.mp e⟩)
  · intro _
    refine ⟨inferInstance, fun _ _ x => ?_⟩
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (x 0) with h|h
    · obtain ⟨y, e⟩ := isUnit_iff_exists_inv.mp h
      exact ⟨y, true, sub_eq_zero.mpr e⟩
    · obtain ⟨y, e⟩ := isUnit_iff_exists_inv.mp h
      exact ⟨y, false, sub_eq_zero.mpr e⟩

lemma Model.isField (h : Model true A) : IsField A where
  exists_pair_ne := h.1.exists_pair_ne
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro x hx
    obtain ⟨y, b, e⟩ := h.2 false 0 (fun _ => x)
    cases b
    · exact False.elim (hx e)
    · exact ⟨y, sub_eq_zero.mp e⟩

open Polynomial in
lemma model_true_iff {K : Type} [Field K] : Model true K ↔ IsAlgClosed K := by
  constructor
  · intro h
    apply IsAlgClosed.of_exists_root
    intro p hm hi
    obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero hi.natDegree_pos.ne'
    obtain ⟨y, b, hy⟩ := h.2 true n (fun i => p.coeff i.val)
    refine ⟨y, ?_⟩
    rw [hm.as_sum, e, ← Fin.sum_univ_eq_sum_range]
    simpa [req, eval_finsetSum] using hy
  · intro _
    refine ⟨inferInstance, fun r n x => ?_⟩
    cases r
    · by_cases hx : x 0 = 0
      · exact ⟨0, false, hx⟩
      · exact ⟨(x 0)⁻¹, true, sub_eq_zero.mpr (mul_inv_cancel₀ hx)⟩
    let p := X^(n+1) + ∑ i, C (x i) * X^i.val
    have hp : p.degree ≠ 0 := by
      rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
      · norm_cast
      · rw [degree_X_pow]; exact degree_sum_fin_lt x
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p hp
    exact ⟨y, true, by simpa [p, req, IsRoot, eval_finsetSum] using hy⟩

open MvPolynomial Filter

/-- A fresh variable test not needing decidable equality of coefficients. -/
def Fresh (k : ℕ) (p : MvPolynomial ℕ A) : Prop :=
  rename (fun i => if i = k then k+1 else i) p = p

lemma Fresh.eval_update {k : ℕ} {p : MvPolynomial ℕ A} (h : Fresh k p)
    (f : A →+* B) (a : ℕ → B) (b : B) :
    eval₂ f (Function.update a k b) p = eval₂ f a p := by
  rw [← (show _ = p from h), eval₂_rename, eval₂_rename]
  congr 1
  funext i
  by_cases hi : i = k <;> simp [hi]

lemma eventually_fresh (p : MvPolynomial ℕ A) : ∀ᶠ k in atTop, Fresh k p := by
  unfold Fresh
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add _ _ h g => filter_upwards [h, g] with k h g; rw [map_add, h, g]
  | mul_X _ i h =>
    filter_upwards [h, eventually_gt_atTop i] with k h g
    rw [map_mul, h, rename_X, ite_eq_right g.ne]

variable {R ι : Type} [CommRing R]
variable (ac : Bool) (e : Expr R ι) (ρ : R →+* A) (a : ι → A)

local notation "P" => MvPolynomial ℕ A

/-- Base step: conclusion (or inconsistency) modulo the hypotheses. -/
def Immediate (I : Ideal P) : Prop :=
  1 ∈ I ∨
    ∃ c ∈ e, ∃ w : Fin c.1 → P, ∀ p ∈ c.2,
      eval₂ (C.comp ρ) (Sum.elim (C ∘ a) w) p ∈ I

def generated (L : List P) : Ideal P :=
  Ideal.span {p | p ∈ L}

lemma mem_generated {L : List P} {p} (h : p ∈ L) :
    p ∈ generated L := Ideal.subset_span h

/-- One step: valid immediately or reducible using a fresh witness. -/
def Step (G : List P → Prop) (L : List P) : Prop :=
  Immediate e ρ a (generated L) ∨
    ∃ (root : Bool) (n : ℕ) (x : Fin (n+1) → P) (k : ℕ),
      (∀ p ∈ L, Fresh k p) ∧ (∀ i, Fresh k (x i)) ∧
      ∀ b, G (req ac root n x (X k) b :: L)

/-- Finite certificate. Well-foundedness is automatic:
dependency strictly increases length. -/
def Good (L : List P) : Prop :=
  ∃ ls : List (List P), L ∈ ls ∧ ∀ l ∈ ls, Step ac e ρ a (· ∈ ls) l

variable {ac e ρ a}

lemma Step.mono {G G' : List P → Prop} {L} (h : Step ac e ρ a G L)
    (h' : ∀ l, G l → G' l) : Step ac e ρ a G' L := by
  rcases h with h|⟨_, _, _, _, f, g, t⟩
  · exact .inl h
  · exact .inr ⟨_, _, _, _, f, g, fun b => h' _ (t b)⟩

lemma good_of_step {L} (h : Step ac e ρ a (Good ac e ρ a) L) :
    Good ac e ρ a L := by
  rcases h with h|⟨r, n, x, k, f, g, t⟩
  · exact ⟨[L], by simp, by simp; exact .inl h⟩
  · obtain ⟨s, ms, hs⟩ := t false
    obtain ⟨u, mu, hu⟩ := t true
    refine ⟨L :: (s ++ u), by simp, ?_⟩
    intro l hl
    simp only [List.mem_cons, List.mem_append] at hl
    rcases hl with rfl|hl|hl
    · exact .inr ⟨r, n, x, k, f, g, by rintro (_|_) <;> simp [ms, mu]⟩
    · exact (hs l hl).mono (fun _ hm => by simp [hm])
    · exact (hu l hl).mono (fun _ hm => by simp [hm])

lemma Immediate.sound {I} (h : Immediate e ρ a I)
    [Nontrivial B] (f : P →+* B) (hf : I ≤ RingHom.ker f) :
    holds e ((f.comp C).comp ρ) (f.comp C ∘ a) := by
  rcases h with h|⟨c, hc, w, hw⟩
  · have : f 1 = 0 := hf h
    simp at this
  · refine ⟨c, hc, f ∘ w, fun p hp => ?_⟩
    have : f (eval₂ _ _ p) = 0 := hf (hw p hp)
    rw [eval₂_comp_left, Sum.comp_elim] at this
    exact this

lemma immediate_of_quotient (I : Ideal P)
    (h : holds e (((Ideal.Quotient.mk I).comp C).comp ρ)
      ((Ideal.Quotient.mk I).comp C ∘ a)) : Immediate e ρ a I := by
  obtain ⟨c, hc, w, hw⟩ := h
  choose z hz using fun i => Ideal.Quotient.mk_surjective (w i)
  right
  refine ⟨c, hc, z, fun p hp => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [eval₂_comp_left, Sum.comp_elim,
    show Ideal.Quotient.mk I ∘ z = w from funext hz]
  exact hw p hp

lemma Good.sound (h : Good ac e ρ a []) (m : Model ac B) (f : A →+* B) :
    holds e (f.comp ρ) (f ∘ a) := by
  classical
  obtain ⟨ls, he, hs⟩ := h
  let s := ls.toFinset.filter fun l => ∃ u, ∀ p ∈ l, eval₂ f u p = 0
  have hne : s.Nonempty := by
    refine ⟨[], Finset.mem_filter.mpr ⟨by simpa, 0, by simp⟩⟩
  obtain ⟨l, hl, hm⟩ := s.exists_max_image List.length hne
  obtain ⟨hl, u, hu⟩ := Finset.mem_filter.mp hl
  rcases hs l (List.mem_toFinset.mp hl) with h|⟨r, n, x, k, fl, fx, t⟩
  · have := m.1
    have heval : (eval₂Hom f u).comp C = f := by ext; simp
    have hle : generated l ≤ RingHom.ker (eval₂Hom f u) := Ideal.span_le.mpr hu
    simpa only [heval] using h.sound _ hle
  · obtain ⟨y, b, hy⟩ := m.2 r n (eval₂Hom f u ∘ x)
    suffices req ac r n x (X k) b :: l ∈ s by simpa using (hm _ this)
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (t b), Function.update u k y, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · have hx : eval₂Hom f (Function.update u k y) ∘ x = eval₂Hom f u ∘ x :=
        funext fun i => (fx i).eval_update f u y
      change eval₂Hom _ _ _ = 0
      rw [req_map, hx]
      simpa using hy
    · rw [(fl p hp).eval_update, hu p hp]

lemma Immediate.of_iSup {I : ℕ → Ideal P} (hI : Monotone I)
    (h : Immediate e ρ a (⨆ i, I i)) : ∃ i, Immediate e ρ a (I i) := by
  have pass : ∀ p ∈ ⨆ i, I i, ∀ᶠ i in atTop, p ∈ I i := by
    intro p hp
    obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed I hI.directed_le).mp hp
    exact (eventually_ge_atTop i).mono (fun _ h => hI h hi)
  rcases h with h|⟨c, hc, w, hw⟩
  · obtain ⟨i, hi⟩ := (pass _ h).exists
    exact ⟨i, .inl hi⟩
  · obtain ⟨i, hi⟩ := ((eventually_all_finite c.2.finite_toSet).mpr
      (fun p hp => pass _ (hw p hp))).exists
    exact ⟨i, .inr ⟨c, hc, w, hi⟩⟩

lemma extend_bad {L : List P} (h : ¬ Good ac e ρ a L)
    (r : Bool) (n : ℕ) (x : Fin (n+1) → P) :
    ∃ L', ¬ Good ac e ρ a L' ∧ generated L ≤ generated L' ∧
      ∃ y b, req ac r n x y b ∈ generated L' := by
  have : ∀ᶠ k in atTop, ∀ p ∈ L, Fresh k p :=
    (eventually_all_finite L.finite_toSet).mpr (fun p _ => eventually_fresh p)
  obtain ⟨k, f, g⟩ := (this.and (eventually_all.mpr fun i => eventually_fresh (x i))).exists
  have : ¬ ∀ b, Good ac e ρ a (req ac r n x (X k) b :: L) :=
    fun t => h (good_of_step (.inr ⟨r, n, x, k, f, g, t⟩))
  obtain ⟨b, hb⟩ := not_forall.mp this
  exact ⟨_, hb, Ideal.span_mono (fun _ hp => List.mem_cons_of_mem _ hp),
    X k, b, mem_generated List.mem_cons_self⟩

local instance polyCountable {ι : Type} [Countable ι] [Countable A] :
    Countable (MvPolynomial ι A) :=
  AddMonoidAlgebra.coeff_injective.countable

lemma exists_bad [Countable A] (h : ¬ Good ac e ρ a []) :
    ∃ I : Ideal P, ¬ Immediate e ρ a I ∧
      ∀ r n (x : Fin (n+1) → P), ∃ y b, req ac r n x y b ∈ I := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (Bool × (Σ n : ℕ, Fin (n+1) → P))
  let T := {L // ¬ Good ac e ρ a L}
  have step (i : ℕ) (l : T) : ∃ l' : T, generated l.val ≤ generated l'.val ∧
      ∃ y b, req ac (f i).1 (f i).2.1 (f i).2.2 y b ∈ generated l'.val := by
    obtain ⟨l', h', g⟩ := extend_bad l.property (f i).1 (f i).2.1 (f i).2.2
    exact ⟨⟨l', h'⟩, g⟩
  choose s sm st using step
  let L : ℕ → T := Nat.rec ⟨[], h⟩ s
  let I := fun i => generated (L i).val
  have hm : Monotone I := monotone_nat_of_le_succ (fun i => sm i (L i))
  refine ⟨⨆ i, I i, ?_, ?_⟩
  · intro he
    obtain ⟨i, hi⟩ := Immediate.of_iSup hm he
    exact (L i).property (good_of_step (.inl hi))
  · intro r n x
    obtain ⟨i, hi⟩ := hf ⟨r, n, x⟩
    obtain ⟨y, b, hy⟩ := st i (L i)
    rw [hi] at hy
    exact ⟨y, b, le_iSup I (i+1) hy⟩

lemma good_iff [Countable A] :
    Good ac e ρ a [] ↔
    ∀ ⦃B : Type⦄ [CommRing B], Model ac B →
    ∀ f : A →+* B, holds e (f.comp ρ) (f ∘ a) := by
  refine ⟨fun h _ _ m f => h.sound m f, fun h => ?_⟩
  by_contra hn
  obtain ⟨I, hi, hs⟩ := exists_bad hn
  let Q := Ideal.Quotient.mk I
  apply hi
  refine immediate_of_quotient I (h ?_ (Q.comp C))
  constructor
  · exact Ideal.Quotient.nontrivial_iff.mpr fun ht => hi (.inl (ht ▸ Submodule.mem_top))
  · intro r n x
    choose p hp using fun i => Ideal.Quotient.mk_surjective (x i)
    obtain ⟨y, b, hy⟩ := hs r n p
    exact ⟨Q y, b, by
      rw [← (show Q ∘ p = x from funext hp), ← req_map]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hy⟩

/-! ### Implication certificates -/

variable (ac)

/-- Equations of a clause. -/
def system (c : Clause R ι) : Eqns R (ι ⊕ Fin c.1) :=
  ⟨c.2⟩

/-- Validity certificate by keeping one Good proof per clause. -/
def Proves (e e' : Expr R ι) : Prop :=
  ∀ c ∈ e, Good ac e' (system c).base ((system c).gen ∘ Sum.inl) []

theorem proves_iff [Countable R] [Countable ι] (e e' : Expr R ι) :
    Proves ac e e' ↔
    ∀ ⦃B : Type⦄ [CommRing B], Model ac B →
    ∀ (f : R →+* B) x, holds e f x → holds e' f x := by
  constructor
  · rintro h _ _ m f x ⟨c, hc, w, hw⟩
    obtain ⟨g, g₁, g₂⟩ := ((system c).exists_hom_iff _ _).mpr hw
    simpa only [g₁, ← Function.comp_assoc, g₂, Sum.elim_comp_inl]
      using (h c hc).sound m g
  · intro h c hc
    have := (system c).quot_surjective.countable
    rw [good_iff]
    intro _ _ m g
    apply h m
    refine holds.map ?_ g
    refine ⟨c, hc, (system c).gen ∘ Sum.inr, ?_⟩
    rw [show Sum.elim ((system c).gen ∘ Sum.inl) ((system c).gen ∘ Sum.inr) =
      (system c).gen by funext x; cases x <;> rfl]
    exact (system c).solves

end Cert

variable {R ι : Type} [CommRing R]

/-- Positive implication on algebraically closed fields. -/
def IsSubAC (p q : Pred R ι) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] [IsAlgClosed K] (f : R →+* K) x, p f x → q f x

variable [Countable R] [Countable ι]
variable {e e' : Expr R ι} {p q : Pred R ι}

open Cert

lemma proves_local_iff (he : Codes e p) (he' : Codes e' q) :
    Proves false e e' ↔ IsSub p q := by
  rw [proves_iff]
  exact ⟨fun h _ _ _ f x hp =>
    (he' f x).mp (h (model_false_iff.mpr ‹_›) f x ((he f x).mpr hp)), by
    intro h _ _ m f x hp
    have := model_false_iff.mp m
    exact (he' f x).mpr (h f x ((he f x).mp hp))⟩

lemma proves_ac_iff (he : Codes e p) (he' : Codes e' q) :
    Proves true e e' ↔ IsSubAC p q := by
  rw [proves_iff]
  refine ⟨fun h _ _ _ f x hp =>
    (he' f x).mp (h (model_true_iff.mpr ‹_›) f x ((he f x).mpr hp)), ?_⟩
  intro h K _ m f x hp
  let := m.isField.toField
  have : IsAlgClosed K := model_true_iff.mp m
  exact (he' f x).mpr (h f x ((he f x).mp hp))

end OAI.NumberTheory.Transcendence.Effective.PP
