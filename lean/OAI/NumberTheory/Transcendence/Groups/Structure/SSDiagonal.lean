module

public import OAI.NumberTheory.Transcendence.Groups.Structure.Jordan
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Algebra.CharP.Algebra
import OAI.NumberTheory.Transcendence.Groups.Spectrum

/-!
# Diagonalization

Further API around matrix semisimplicity. Also unipotence and
orders of elements of GL in positive characteristic.
-/

public section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Polynomial

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
variable {A : Matrix n n K}

theorem IsSS.of_pow {m : ℕ} (hm : (m : K) ≠ 0) (ha : A ^ m = 1) : IsSS A :=
  isSS_iff_exists_annihilator.mpr
    ⟨_, (separable_X_pow_sub_C 1 hm one_ne_zero).squarefree, by simp [ha]⟩

theorem isSS_diagonal (d : n → K) : IsSS (diagonal d) := by
  classical
  let q : K[X] := ∏ x : Set.range d, (X - C x.val)
  have hq : q.Separable := separable_prod_X_sub_C_iff.mpr Subtype.val_injective
  refine isSS_iff_exists_annihilator.mpr ⟨q, hq.squarefree, ?_⟩
  have ev : aeval d q = 0 := by
    ext i
    simp only [q, map_prod, Finset.prod_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨d i, i, rfl⟩ : Set.range d)) ?_
    simp
  change aeval ((diagonalAlgHom K) d) q = 0
  rw [aeval_algHom_apply, ev, map_zero]

theorem IsSS.exists_eigenbasis [IsAlgClosed K] (h : IsSS A) :
    ∃ (b : Module.Basis n K (n → K)) (d : n → K), ∀ i, A *ᵥ b i = d i • b i := by
  let S := {v : n → K | ∃ x : K, A *ᵥ v = x • v}
  have hs : ⊤ ≤ Submodule.span K S := by
    rw [← Module.End.IsSemisimple.iSup_eigenspace_eq_top h]
    refine iSup_le (fun x v hv => Submodule.subset_span ⟨x, ?_⟩)
    exact Module.End.mem_eigenspace_iff.mp hv
  let b' := Module.Basis.ofSpan hs
  let b := b'.reindex (b'.indexEquiv (Pi.basisFun K n))
  have hex (i) : ∃ x : K, A *ᵥ b i = x • b i :=
    Module.Basis.ofSpan_subset hs (by
      rw [show b = b'.reindex _ from rfl, Module.Basis.reindex_apply]; exact ⟨_, rfl⟩)
  exact ⟨b, Classical.skolem.mp hex⟩

theorem IsSS.conj (h : IsSS A) (B : GL n K) : IsSS (B.val * A * B⁻¹.val) := by
  let f : Matrix n n K ≃ₐ[K] Matrix n n K :=
    MulSemiringAction.toAlgEquiv _ _ (ConjAct.toConjAct B)
  obtain ⟨q, hq, e⟩ := isSS_iff_exists_annihilator.mp h
  refine isSS_iff_exists_annihilator.mpr ⟨q, hq, show aeval (f A) q = _ from ?_⟩
  rw [aeval_algHom_apply, e, map_zero]

private theorem diagonal_of_basis {b : Module.Basis n K (n → K)} {d : n → K}
    (h : ∀ i, A *ᵥ b i = d i • b i) :
    ∃ B : GL n K, A = B.val * diagonal d * B⁻¹.val := by
  let b' := Pi.basisFun K n
  let B : GL n K :=
    ⟨b'.toMatrix b, b.toMatrix b',
     by rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self],
     by rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]⟩
  have entry (i j) : B.val i j = b j i := Pi.basisFun_repr ..
  have e : A * B.val = B.val * diagonal d := by
    ext i j
    rw [mul_diagonal, entry, mul_comm, mul_apply]
    simp only [entry]
    exact congrFun (h j) i
  exact ⟨B, by rw [← e, mul_assoc, Units.mul_inv, mul_one]⟩

theorem IsSS.exists_diagonal [IsAlgClosed K] (h : IsSS A) :
    ∃ (B : GL n K) (d : n → K), A = B.val * diagonal d * B⁻¹.val := by
  obtain ⟨b, d, hb⟩ := h.exists_eigenbasis
  obtain ⟨B, e⟩ := diagonal_of_basis hb
  exact ⟨B, d, e⟩

private theorem fiber_count [DecidableEq K] {ι : Type*} [Fintype ι] (a : ι → K) (x : K) :
    (∏ i, (X - C (a i))).roots.count x = Fintype.card {i // a i = x} := by
  have root : (∏ i, (X - C (a i))).roots = Finset.univ.val.map a := by
    convert roots_multiset_prod_X_sub_C (Finset.univ.val.map a) using 2
    rw [Multiset.map_map]
    rfl
  rw [root, Multiset.count_map, Fintype.card_subtype]
  simp_rw [show ∀ i, (a i = x) = (x = a i) from fun _ => propext eq_comm]
  rfl

omit [DecidableEq n] in
theorem exists_equiv_of_prod_X_sub_C_eq {n' : Type*} [Fintype n'] {d : n → K} {d' : n' → K}
    (h : ∏ i, (X - C (d i)) = ∏ i, (X - C (d' i))) :
    ∃ e : n ≃ n', ∀ i, d' (e i) = d i := by
  classical
  refine ⟨_, Equiv.ofFiberEquiv_map (fun x => Fintype.equivOfCardEq ?_)⟩
  exact (fiber_count d x).symm.trans
    ((congrArg (fun q => q.roots.count x) h).trans (fiber_count d' x))

theorem IsSS.exists_diagonal_of_charpoly [IsAlgClosed K] {d : n → K}
    (h : IsSS A) (hc : A.charpoly = ∏ i, (X - C (d i))) :
    ∃ B : GL n K, A = B.val * diagonal d * B⁻¹.val := by
  obtain ⟨b, d', hb⟩ := h.exists_eigenbasis
  obtain ⟨B, hB⟩ := diagonal_of_basis hb
  rw [hB, coe_units_inv, charpoly_units_conj, charpoly_diagonal] at hc
  obtain ⟨e, he⟩ := exists_equiv_of_prod_X_sub_C_eq hc.symm
  exact diagonal_of_basis (b := b.reindex e.symm) (fun i => by
    rw [Module.Basis.reindex_apply, e.symm_symm, hb, he])

variable {g : GL n K}

theorem IsUnip.eq_one_of_root (h : IsUnip g) {x : K} (hx : g.val.charpoly.IsRoot x) : x = 1 := by
  obtain ⟨v, hv, e⟩ := isRoot_charpoly_iff.mp hx
  have e' (m : ℕ) : (g.val - 1) ^ m *ᵥ v = (x - 1) ^ m • v := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, e, one_mulVec,
          pow_succ, mul_smul, sub_smul, one_smul]
  obtain ⟨m, hm⟩ := h
  specialize e' m
  rw [hm, zero_mulVec] at e'
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (smul_eq_zero.mp e'.symm |>.resolve_right hv))

theorem isUnip_iff_roots [IsAlgClosed K] :
    IsUnip g ↔ ∀ x, g.val.charpoly.IsRoot x → x = 1 := by
  refine ⟨fun h _ => h.eq_one_of_root, fun h => ?_⟩
  have e := (IsAlgClosed.splits _).eq_prod_roots_of_monic g.val.charpoly_monic
  rw [Multiset.map_congr (g := fun _ => X - 1) rfl (fun x hx => by
    rw [h x (isRoot_of_mem_roots hx), map_one]), Multiset.map_const', Multiset.prod_replicate] at e
  have : aeval g.val g.val.charpoly = 0 := g.val.aeval_self_charpoly
  rw [e, map_pow, map_sub, aeval_X, map_one] at this
  exact ⟨_, this⟩

variable (p : ℕ) [hp : Fact p.Prime] [CharP K p]

theorem isUnip_iff_pow :
    IsUnip g ↔ ∃ m : ℕ, g ^ p ^ m = 1 := by
  have key (m : ℕ) : (g.val - 1) ^ p ^ m = 0 ↔ g ^ p ^ m = 1 := by
    cases isEmpty_or_nonempty n
    · exact iff_of_true (Subsingleton.elim ..) (Subsingleton.elim ..)
    have : CharP (Matrix n n K) p := charP_of_injective_ringHom (algebraMap K _).injective p
    rw [sub_pow_char_pow_of_commute p m (.one_right _), one_pow, sub_eq_zero,
      ← Units.val_pow_eq_pow_val]
    rw [Units.ext_iff]
    rfl
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt d hp.out.one_lt
    exact ⟨m, (key m).mp (pow_eq_zero_of_le hm.le h)⟩
  · rintro ⟨m, h⟩
    exact ⟨_, (key m).mpr h⟩

theorem root_pow_of_fixed (hf : A.map (frobenius K p) = A) {x}
    (hx : A.charpoly.IsRoot x) :
    x ^ p ^ (Fintype.card n).factorial = x := by
  classical
  let S := A.charpoly.roots.toFinset
  have mem (y) : y ∈ S ↔ A.charpoly.IsRoot y :=
    Multiset.mem_toFinset.trans (mem_roots A.charpoly_monic.ne_zero)
  have fr_mem (y : S) : frobenius K p y.val ∈ S := by
    have := ((mem _).mp y.prop).map (f := frobenius K p)
    rw [← Matrix.charpoly_map, hf] at this
    exact (mem _).mpr this
  let f : Equiv.Perm S := Equiv.ofBijective (fun y => ⟨_, fr_mem y⟩)
    (Finite.injective_iff_bijective.mp (fun _ _ h =>
      Subtype.ext ((frobenius K p).injective (congrArg Subtype.val h))))
  have hd : Fintype.card (Equiv.Perm S) ∣ (Fintype.card n).factorial := by
    rw [Fintype.card_perm, Fintype.card_coe]
    exact Nat.factorial_dvd_factorial ((Multiset.toFinset_card_le _).trans
      (A.charpoly.card_roots'.trans_eq A.charpoly_natDegree_eq_dim))
  have pow : f ^ (Fintype.card n).factorial = 1 := by
    obtain ⟨d, hd⟩ := hd
    rw [hd, pow_mul, pow_card_eq_one, one_pow]
  have e (y : S) (a : ℕ) : ((f ^ a) y).val = y.val ^ p ^ a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ, pow_mul, ← ih]
      rfl
  simpa [pow] using (e ⟨x, (mem _).mpr hx⟩ (Fintype.card n).factorial).symm

theorem isUnip_pow_of_fixed [IsAlgClosed K]
    (hf : GeneralLinearGroup.map (frobenius K p) g = g) :
    IsUnip (g ^ (p ^ (Fintype.card n).factorial - 1)) := by
  refine isUnip_iff_roots.mpr (fun y hy => ?_)
  obtain ⟨x, hx, rfl⟩ := (isRoot_charpoly_pow _).mp hy
  apply mul_right_cancel₀ (ne_zero_of_isRoot_charpoly_gl hx)
  rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos), one_mul]
  exact root_pow_of_fixed p (congrArg Units.val hf) hx

end OAI.NumberTheory.Transcendence.Groups
