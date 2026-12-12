module

public import OAI.NumberTheory.Transcendence.Groups.Arith.Defs
import OAI.NumberTheory.Transcendence.Groups.Chevalley.Line
import OAI.NumberTheory.Transcendence.Groups.Spectrum
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral neatness as Zariski isolation of powers

Neatness of a single element, in one faithful representation, implies any
closed subgroup containing a positive power contains the element. This
follows from Chevalley: an eigenline for a power acting in a tensor space
will be an eigenline for the element itself, by the spectral condition.

Conversely this isolation property implies neatness (apply it to a vector
stabilizer in a tensor space). Hence the matrix criterion in `Neat` is
independent of coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Polynomial

variable {n : Type} [Fintype n] [DecidableEq n] {u : GL n ℂ}

private def eigGroup (u : GL n ℂ) : Subgroup ℂˣ :=
  Subgroup.closure {a | a.val ∈ spectrum ℂ u.val}

private lemma eval_eig (e : TensorExpr) (a : ℂˣ)
    (h : (e.eval u).val.charpoly.IsRoot a.val) :
    a ∈ eigGroup u := by
  induction e generalizing a with
  | x => exact Subgroup.subset_closure (mem_spectrum_iff_isRoot_charpoly.mpr h)
  | one =>
    rw [TensorExpr.eval_one, Units.val_one, isRoot_charpoly_one] at h
    rw [show a = 1 from Units.ext h.2]
    exact (eigGroup u).one_mem
  | plus z y ih jh =>
    rw [TensorExpr.eval_plus, isRoot_charpoly_glSum] at h
    exact h.elim (ih a) (jh a)
  | tens z y ih jh =>
    rw [TensorExpr.eval_tens, isRoot_charpoly_glTens] at h
    obtain ⟨b, c, hb, hc, he⟩ := h
    let b' := Units.mk0 b (ne_zero_of_isRoot_charpoly_gl hb)
    let c' := Units.mk0 c (ne_zero_of_isRoot_charpoly_gl hc)
    rw [← show b' * c' = a from Units.ext he]
    exact (eigGroup u).mul_mem (ih b' hb) (jh c' hc)
  | dual z ih =>
    rw [TensorExpr.eval_dual, isRoot_charpoly_glDual, ← Units.val_inv_eq_inv_val] at h
    exact (eigGroup u).inv_mem_iff.mp (ih _ h)

private lemma neat_eval (h : NeatElement u) (e : TensorExpr) : NeatElement (e.eval u) :=
  fun _ ha => h _ ((Subgroup.closure_le (K := eigGroup u)).mpr
    (fun _ hc => eval_eig e _ (mem_spectrum_iff_isRoot_charpoly.mp hc)) ha)

private lemma exists_eval_eig (a : ℂˣ) (h : a ∈ eigGroup u) :
    ∃ e : TensorExpr, (e.eval u).val.charpoly.IsRoot a.val := by
  induction h using Subgroup.closure_induction with
  | mem _ h => exact ⟨.x, mem_spectrum_iff_isRoot_charpoly.mp h⟩
  | one =>
    refine ⟨.one, ?_⟩
    rw [TensorExpr.eval_one, Units.val_one, isRoot_charpoly_one]
    exact ⟨⟨()⟩, rfl⟩
  | mul a b _ _ ih jh =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := jh
    exact ⟨.tens e d, isRoot_charpoly_glTens.mpr ⟨_, _, he, hd, rfl⟩⟩
  | inv a _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨.dual e, ?_⟩
    rwa [TensorExpr.eval_dual, isRoot_charpoly_glDual, Units.val_inv_eq_inv_val, inv_inv]

variable {m : ℕ}

private lemma spec_inj (h : NeatElement u) (hm : 0 < m) :
    Set.InjOn (· ^ m) (spectrum ℂ u.val) := by
  intro a ha b hb he
  let x := Units.mk0 a (ne_zero_of_isRoot_charpoly_gl (mem_spectrum_iff_isRoot_charpoly.mp ha))
  let y := Units.mk0 b (ne_zero_of_isRoot_charpoly_gl (mem_spectrum_iff_isRoot_charpoly.mp hb))
  exact congrArg Units.val (div_eq_one.mp
    (h (x / y) ((eigGroup u).div_mem (Subgroup.subset_closure ha) (Subgroup.subset_closure hb))
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by rw [div_pow, div_eq_one]; exact Units.ext he⟩)))

private lemma eigenline_of_pow (h : NeatElement u) (hm : 0 < m) (v : n → ℂ) (hv : v ≠ 0)
    (hv' : u.val ^ m *ᵥ v ∈ ℂ ∙ v) : u.val *ᵥ v ∈ ℂ ∙ v := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv'
  obtain ⟨b, hb, rfl⟩ := (isRoot_charpoly_pow m).mp (isRoot_charpoly_iff.mpr ⟨v, hv, ha.symm⟩)
  have bs := mem_spectrum_iff_isRoot_charpoly.mpr hb
  let q := ∑ i ∈ Finset.range m, X ^ i * C b ^ (m-1-i)
  have eq : q * (X - C b) = X ^ m - C (b ^ m) := by
    rw [map_pow]
    exact geom_sum₂_mul ..
  have unit : IsUnit (aeval u.val q) := by
    rw [← spectrum.zero_notMem_iff ℂ, spectrum.map_polynomial_aeval_of_nonempty _ _ ⟨b, bs⟩]
    rintro ⟨c, hc, hq : q.eval c = 0⟩
    have e : c = b :=
      spec_inj h hm hc bs (by
        simpa [hq, eq_comm (a := (0:ℂ)), sub_eq_zero] using congrArg (eval c) eq)
    subst c
    rw [show q.eval b = m * b ^ (m-1) by simp [q, eval_finsetSum, geom_sum₂_self]] at hq
    exact mul_ne_zero (by exact_mod_cast hm.ne')
      (pow_ne_zero _ (ne_zero_of_isRoot_charpoly_gl hb)) hq
  have z : aeval u.val (X - C b) *ᵥ v = 0 := by
    apply mulVec_injective_of_isUnit unit
    rw [mulVec_zero, mulVec_mulVec, ← map_mul, eq]
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one,
      smul_mulVec, one_mulVec, ha, sub_self]
  rw [map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one,
    smul_mulVec, one_mulVec, sub_eq_zero] at z
  exact Submodule.mem_span_singleton.mpr ⟨b, z.symm⟩

public lemma NeatElement.mem_of_pow_mem (h : NeatElement u)
    {H : Subgroup (GL n ℂ)} (hH : ZClosed (SetLike.coe H)) (hm : 0 < m)
    (hu : u ^ m ∈ H) : u ∈ H := by
  obtain ⟨e, v, -, -, hv, he⟩ := chevalley_line ℂ H hH (definedOver_complex _)
  rw [he, map_pow, Units.val_pow_eq_pow_val] at hu
  exact (he _).mpr (eigenline_of_pow (neat_eval h e) hm v hv hu)

public lemma neatElement_iff :
    NeatElement u ↔ ∀ H : Subgroup (GL n ℂ), ZClosed (SetLike.coe H) →
      ∀ m : ℕ, 0 < m → u ^ m ∈ H → u ∈ H := by
  refine ⟨fun h _ hH _ => h.mem_of_pow_mem hH, ?_⟩
  intro h a ha hf
  obtain ⟨e, he⟩ := exists_eval_eig a ha
  obtain ⟨v, hv, he⟩ := isRoot_charpoly_iff.mp he
  obtain ⟨m, hm, ha⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have hp (k : ℕ) : (e.eval (u ^ k)).val *ᵥ v = (a^k).val • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, map_mul, Units.val_mul, ← mulVec_mulVec, he, mulVec_smul, ih,
        smul_smul, pow_succ', Units.val_mul]
  have hv' : (e.eval u).val *ᵥ v = v :=
    h _ ((zClosed_stabilizer_vec v).comap e.regular_eval) m hm (show
      (e.eval (u ^ m)).val *ᵥ v = v by rw [hp, ha, Units.val_one, one_smul])
  exact Units.ext (smul_left_injective ℂ hv (he.symm.trans (hv'.trans (one_smul ℂ v).symm)))

/-- Intrinsic neatness criterion, independent of faithful representation. -/
public lemma neat_iff {G : Subgroup (GL n ℂ)} (hG : ZClosed (SetLike.coe G))
    (Γ : Subgroup G) :
    Neat Γ ↔ ∀ g ∈ Γ, ∀ H : Subgroup G, ZClosed (SetLike.coe H) →
      ∀ m : ℕ, 0 < m → g ^ m ∈ H → g ∈ H := by
  constructor
  · intro h g hg H hH m hm hgm
    exact (Subgroup.mem_map_iff_mem G.subtype_injective).mp
      ((h g hg).mem_of_pow_mem (hG.map_subtype hH) hm ⟨g^m, hgm, rfl⟩)
  · intro h g hg
    apply neatElement_iff.mpr
    intro H hH m hm hgm
    exact h g hg _ (hH.comap (regular_subgroup_subtype G)) m hm hgm

end OAI.NumberTheory.Transcendence.Groups
