module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Dieudonné–Manin via cyclic relations

Here we isolate the linear-algebra part. Two equation-solving inputs about
the standard blocks suffice:

* For a monic Frobenius polynomial with some lower nonzero coefficient,
  some standard block of dimension ≤ the degree has a nonzero vector
  solving this relation.
* On each standard block, each positive-degree binomial (monic) acts
  surjectively.

Indeed: a simple invariant subspace is cyclic. By (1) it maps nontrivially to a
standard block. This map is injective by simplicity, so an isomorphism by
dimension. Having split the quotient into blocks by induction, (2) helps
lift each of them.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dieudonne

open Function Module

variable {K : Type} [Field K] (σ : K →+* K) (p : K)

scoped instance (q : ℚ) : NeZero q.den := ⟨q.den_ne_zero⟩

theorem cycle_step {n : ℕ} [NeZero n] (i : Fin n) :
    (i + 1 = 0 ∧ i.val + 1 = n) ∨
    (i + 1 ≠ 0 ∧ i.val + 1 = (i + 1).val) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [Ne, Fin.ext_iff (a := i + 1), Fin.val_zero, Fin.val_add_one]
    split
    · subst i; exact .inl ⟨rfl, rfl⟩
    · omega

/-- The standard block of slope `q`. -/
def shift (q : ℚ) : (Fin q.den → K) →ₛₗ[σ] (Fin q.den → K) where
  toFun x i := (if i = 0 then p ^ q.num else 1) * σ (x (i - 1))
  map_add' x y := by ext; simp [mul_add]
  map_smul' a x := by ext; simp [mul_left_comm]

lemma shift_apply (q : ℚ) (x : Fin q.den → K) (i : Fin q.den) :
    shift σ p q x i = (if i = 0 then p ^ q.num else 1) * σ (x (i - 1)) := rfl

lemma shift_basis (q : ℚ) (i : Fin q.den) :
    shift σ p q (Pi.basisFun K _ i) =
      (if i + 1 = 0 then p ^ q.num else 1) • Pi.basisFun K _ (i + 1) := by
  ext j
  simp only [shift_apply, Pi.basisFun_apply, Pi.smul_apply, Pi.single_apply, sub_eq_iff_eq_add]
  by_cases h : j = i + 1
  · subst j; simp
  · simp [h]

lemma shift_basis_iterate (q : ℚ) (i : Fin q.den) :
    (shift σ p q)^[i.val] (Pi.basisFun K _ 0) = Pi.basisFun K _ i := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    let j : Fin q.den := ⟨i, by omega⟩
    rw [Fin.val_mk, iterate_succ_apply', ih j.isLt, shift_basis]
    rcases cycle_step j with h | h
    · exact (hi.ne h.2).elim
    · rw [ite_eq_right h.1, one_smul]
      exact congrArg _ (Fin.ext h.2.symm)

lemma shift_basis_wrap (q : ℚ) :
    (shift σ p q)^[q.den] (Pi.basisFun K _ 0) = p ^ q.num • Pi.basisFun K _ 0 := by
  let i : Fin q.den := 0 - 1
  have hi : i + 1 = 0 := sub_add_cancel ..
  have hd : q.den = i.val + 1 := ((cycle_step i).resolve_right fun h => h.1 hi).2.symm
  conv_lhs => arg 2; rw [hd]
  rw [iterate_succ_apply', shift_basis_iterate, shift_basis, hi, ite_eq_left rfl]

structure Solvable : Prop where
  root {d : ℕ} (a : Fin d → K) (ha : ∃ i, a i ≠ 0) :
    ∃ q : ℚ, q.den ≤ d ∧ ∃ w ≠ 0, (shift σ p q)^[d] w =
      ∑ i : Fin d, a i • (shift σ p q)^[i.val] w
  surj (q : ℚ) {d : ℕ} (hd : 0 < d) (a : K) :
    Surjective (fun w => (shift σ p q)^[d] w - a • w)

variable {σ p}
variable {V : Type} [AddCommGroup V] [Module K V]
variable {F : V →ₛₗ[σ] V}

/-- No proper nonzero invariant subspace. -/
def Simple (F : V →ₛₗ[σ] V) : Prop :=
  ∀ S : Submodule K V, (∀ x ∈ S, F x ∈ S) → S ≠ ⊥ → S = ⊤

section Simple

variable [FiniteDimensional K V]

lemma exists_simple [Nontrivial V] (F : V →ₛₗ[σ] V) :
    ∃ (S : Submodule K V) (h : ∀ x ∈ S, F x ∈ S),
      S ≠ ⊥ ∧ Simple (F.restrict h) := by
  obtain ⟨S, ⟨hne, h⟩, hmin⟩ := (measure fun S : Submodule K V => finrank K S).wf.has_min
    {S | S ≠ ⊥ ∧ (∀ x ∈ S, F x ∈ S)} ⟨⊤, top_ne_bot, fun _ _ => trivial⟩
  refine ⟨S, h, hne, fun T hT hn => ?_⟩
  have hi := Submodule.map_injective_of_injective S.subtype_injective
  apply hi
  rw [Submodule.map_subtype_top]
  refine Submodule.eq_of_le_of_finrank_le (S.map_subtype_le T) (not_lt.mp (hmin _ ⟨?_, ?_⟩))
  · rw [← Submodule.map_bot S.subtype]
    exact fun he => hn (hi he)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hT x hx, rfl⟩

lemma Simple.cyclic (hs : Simple F) {v : V} (hv : v ≠ 0) :
    ∃ b : Basis (Fin (finrank K V)) K V, ∀ i, b i = F^[i.val] v := by
  let S (n : ℕ) := Submodule.span K (Set.range fun i : Fin n => F^[i.val] v)
  have mem (n i : ℕ) (hi : i < n) : F^[i] v ∈ S n := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have bound (n : ℕ) (h : S n ≠ ⊤) : n ≤ finrank K (S n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hle : S n ≤ S (n+1) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact mem _ _ (Nat.lt_succ_of_lt i.isLt)
      have hn : S (n+1) ≠ ⊥ := fun he =>
        hv (show v ∈ (⊥ : Submodule K V) from he ▸ mem (n+1) 0 (Nat.zero_lt_succ _))
      have hlt := lt_of_le_of_ne hle (fun he => h <| hs _ (by
        rw [← he]
        change S n ≤ Submodule.comap F (S n)
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        change F (F^[i.val] v) ∈ S n
        rw [← iterate_succ_apply' F, he]
        exact mem _ _ (Nat.succ_lt_succ i.isLt)) hn)
      exact (ih (ne_top_of_lt hlt)).trans_lt (Submodule.finrank_lt_finrank_of_lt hlt)
  have ht : S (finrank K V) = ⊤ :=
    of_not_not fun h => (Submodule.finrank_lt h).not_ge (bound _ h)
  exact ⟨basisOfTopLeSpanOfCardEqFinrank _ ht.ge (Fintype.card_fin _), fun i =>
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank ..) i⟩

/-- A simple isocrystal is a standard block. -/
lemma Simple.classify [Nontrivial V] (solve : Solvable σ p)
    (hs : Simple F) (hi : Injective F) :
    ∃ (q : ℚ) (e : V ≃ₗ[K] (Fin q.den → K)), Semiconj e F (shift σ p q) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let d := finrank K V
  obtain ⟨b, hb⟩ := hs.cyclic hv
  let a : Fin d → K := b.repr (F^[d] v)
  have rel : F^[d] v = ∑ i : Fin d, a i • b i := (b.sum_repr _).symm
  have ha : ∃ i, a i ≠ 0 := by
    by_contra! h
    apply hv
    apply hi.iterate d
    rw [rel, iterate_fixed (map_zero F)]
    simp [h]
  obtain ⟨q, hq, w, hw, sol⟩ := solve.root a ha
  let g := b.constr K fun i => (shift σ p q)^[i.val] w
  have gb (i : Fin d) : g (b i) = _ := b.constr_basis _ _ i
  have hg (i : ℕ) (hi : i ≤ d) : g (F^[i] v) = (shift σ p q)^[i] w := by
    rcases hi.eq_or_lt with rfl | h
    · rw [sol, rel]
      simp only [map_sum, map_smul, gb]
    · exact (congrArg g (hb ⟨i, h⟩).symm).trans (gb _)
  have commute : Semiconj g F (shift σ p q) := by
    suffices g.comp F = (shift σ p q).comp g from fun x => DFunLike.congr_fun this x
    refine b.ext fun i => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, gb i, hb i, ← iterate_succ_apply' F,
      hg _ i.isLt, iterate_succ_apply']
  have inj : Injective g := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hn
    have top := hs _ (fun x hx => LinearMap.mem_ker.mpr (by
      rw [commute x, LinearMap.mem_ker.mp hx, map_zero])) hn
    have hz : g v = 0 := LinearMap.mem_ker.mp (top.symm ▸ Submodule.mem_top)
    exact hw ((hg 0 (Nat.zero_le _)).symm.trans hz)
  have dim := le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
    (by rw [Module.finrank_fin_fun]; exact hq)
  exact ⟨q, LinearEquiv.ofInjectiveOfFinrankEq g inj dim, commute⟩

end Simple

section Lifting

/-- Existence of a basis organized into cyclic chains. -/
def Normal (p : K) (F : V →ₛₗ[σ] V) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (q : I → ℚ) (v : I → V),
    (∀ i, F^[(q i).den] (v i) = p ^ (q i).num • v i) ∧
    (∑ i, (q i).den) = finrank K V ∧
    Submodule.span K (Set.range (fun i : Σ j, Fin (q j).den => F^[i.2.val] (v i.1))) = ⊤

lemma iter_sub (F : V →ₛₗ[σ] V) (d : ℕ) (x y : V) :
    F^[d] (x - y) = F^[d] x - F^[d] y := by
  induction d with
  | zero => rfl
  | succ d ih => rw [iterate_succ_apply', ih, map_sub, iterate_succ_apply', iterate_succ_apply']

variable {q : ℚ} {S : Submodule K V} {G : (V ⧸ S) →ₛₗ[σ] (V ⧸ S)}
variable (solve : Solvable σ p)
variable (e : (Fin q.den → K) ≃ₗ[K] S)
variable (he : Semiconj (S.subtype.comp e.toLinearMap) (shift σ p q) F) (hG : Semiconj S.mkQ F G)

include solve he hG

lemma lift {d : ℕ} (hd : 0 < d) (a : K) {x : V ⧸ S} (rel : G^[d] x = a • x) :
    ∃ y : V, S.mkQ y = x ∧ F^[d] y = a • y := by
  obtain ⟨y, rfl⟩ := S.mkQ_surjective x
  have hy : F^[d] y - a • y ∈ S := by
    rw [← S.ker_mkQ, LinearMap.mem_ker, map_sub, map_smul, hG.iterate_right d y, rel, sub_self]
  obtain ⟨z, hz⟩ := e.surjective ⟨_, hy⟩
  obtain ⟨w, rfl⟩ := solve.surj q hd a z
  let ι := S.subtype.comp e.toLinearMap
  refine ⟨y - ι w, ?_, ?_⟩
  · have h0 : S.mkQ (ι w) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (e w).property
    rw [map_sub, h0, sub_zero]
  · rw [iter_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub, ← he.iterate_right d w, ← map_smul,
      ← map_sub]
    exact congrArg Subtype.val hz.symm

lemma quotient_injective (hi : Injective F) : Injective G := by
  refine (injective_iff_map_eq_zero G).mpr (fun x hx => ?_)
  obtain ⟨y, rfl, hy⟩ := lift solve e he hG Nat.zero_lt_one 0 (x := x) (by simpa)
  have h : y = 0 := hi (by simpa using hy)
  rw [h, map_zero]

lemma lift_normal [FiniteDimensional K V] (ng : Normal p G) : Normal p F := by
  obtain ⟨I, inst, s, v, rel, card, span⟩ := ng
  choose x mx relx using fun i => lift solve e he hG (s i).den_pos _ (rel i)
  let ι := S.subtype.comp e.toLinearMap
  let b := Pi.basisFun K (Fin q.den)
  let t (i : Option I) := i.elim q s
  let y (i : Option I) := i.elim (ι (b 0)) x
  refine ⟨Option I, inferInstance, t, y, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · exact (he.iterate_right q.den (b 0)).symm.trans
        ((congrArg ι (shift_basis_wrap σ p q)).trans (map_smul _ _ _))
    · exact relx i
  · rw [Fintype.sum_option, add_comm]
    change (∑ i, (s i).den) + q.den = _
    have dim := e.finrank_eq
    rw [Module.finrank_fin_fun] at dim
    rw [card, dim, S.finrank_quotient_add_finrank]
  · let T := Submodule.span K (Set.range (fun i : Σ j, Fin (t j).den => F^[i.2.val] (y i.1)))
    have hS : S ≤ T := by
      have h : (⊤ : Submodule K (Fin q.den → K)) ≤ Submodule.comap ι T := by
        rw [← b.span_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hi := he.iterate_right i.val (b 0)
        unfold b at hi
        rw [shift_basis_iterate] at hi
        change ι (b i) ∈ T
        exact Submodule.subset_span ⟨⟨none, i⟩, hi.symm⟩
      intro z hz
      obtain ⟨u, hu⟩ := e.surjective ⟨z, hz⟩
      rw [show z = ι u from congrArg Subtype.val hu.symm]
      exact h Submodule.mem_top
    have him : T.map S.mkQ = ⊤ := by
      apply top_unique
      rw [← span, Submodule.span_le]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨⟨some i, j⟩, rfl⟩,
        (hG.iterate_right j.val (x i)).trans (congrArg _ (mx i))⟩
    have h := Submodule.comap_map_eq S.mkQ T
    rw [him, Submodule.comap_top, S.ker_mkQ, sup_eq_left.mpr hS] at h
    exact h.symm

end Lifting

theorem normal [FiniteDimensional K V] (solve : Solvable σ p) (hi : Injective F) :
    Normal p F := by
  induction hdim : finrank K V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    subst n
    cases subsingleton_or_nontrivial V
    · exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim,
        by simp [Module.finrank_zero_of_subsingleton], Subsingleton.elim ..⟩
    obtain ⟨S, h, hn, hs⟩ := exists_simple F
    have pos : 0 < finrank K S := Submodule.one_le_finrank_iff.mpr hn
    have : Nontrivial S := finrank_pos_iff.mp pos
    obtain ⟨q, e, he⟩ := hs.classify solve (fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)))
    have he' : Semiconj (S.subtype.comp e.symm.toLinearMap) (shift σ p q) F := by
      intro w
      have h' : e.symm (shift σ p q w) = (F.restrict h) (e.symm w) := by
        apply e.injective
        rw [he _, e.apply_symm_apply, e.apply_symm_apply]
      exact congrArg Subtype.val h'
    let G := S.mapQ S F (fun x => h x)
    have hG : Semiconj S.mkQ F G := fun _ => rfl
    have lt : finrank K (V ⧸ S) < finrank K V := by
      conv_rhs => rw [← S.finrank_quotient_add_finrank]
      exact Nat.lt_add_of_pos_right pos
    exact lift_normal solve _ he' hG (ih _ lt (quotient_injective solve _ he' hG hi) rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Dieudonne
