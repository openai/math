module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.Module.Submodule.Union
import OAI.NumberTheory.Transcendence.MumfordTate.J.LWJet
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation


noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.J.LW

open Set Module

variable {K F : Type} [Field K] [Field F] [Algebra K F]

section Short

variable {D D' : Derivation K F F} {x y : F}

def Short (D : Derivation K F F) (x : F) : Prop := ∃ n, dn D n x = 0

theorem short_of_killed (h : D x = 0) : Short D x := ⟨1,h⟩


theorem short_iff :
    Short D x ↔ x ∈ End.genEigenspace D.toLinearMap 0 ⊤ := by
  rw [End.mem_genEigenspace_top, zero_smul, sub_zero]
  rfl

theorem Short.add_der (h : Commute (D.toLinearMap : End K F) D'.toLinearMap)
    (hx : Short D x) (hx' : Short D' x) : Short (D+D') x := by
  rw [short_iff] at *
  simpa only [add_zero, top_add] using!
    End.genEigenspace_inf_le_add _ _ 0 0 ⊤ ⊤ h ⟨hx,hx'⟩

theorem Short.smul_der (a : K) (hx : Short D x) : Short (a • D) x := by
  rw [short_iff] at *
  simpa only [mul_zero] using! End.genEigenspace_le_smul _ _ a _ hx

theorem dn_zero_mono {m n : ℕ} (hm : dn D m x = 0) (hn : m ≤ n) : dn D n x = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact hm
  | succ n _ ih => rw [dn_succ', ih, map_zero]

theorem Short.mul (hx : Short D x) (hy : Short D y) : Short D (x*y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  refine ⟨m+n, ?_⟩
  rw [dn_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : m ≤ ij.1
  · rw [dn_zero_mono hm h, zero_mul, mul_zero]
  · rw [dn_zero_mono hn (by omega), mul_zero, mul_zero]

theorem Short.add (hx : Short D x) (hy : Short D y) : Short D (x+y) := by
  rw [short_iff] at *
  exact Submodule.add_mem _ hx hy

def shortAlgebra (D : Derivation K F F) : Subalgebra K F where
  carrier := {x | Short D x}
  add_mem' := Short.add
  mul_mem' := Short.mul
  algebraMap_mem' a := short_of_killed (D.map_algebraMap a)

theorem Short.der (h : Commute (D.toLinearMap : End K F) D'.toLinearMap)
    (hx : Short D x) : Short D (D' x) := by
  obtain ⟨n,hn⟩ := hx
  refine ⟨n, ?_⟩
  rw [show dn D n (D' x) = D' (dn D n x) from DFunLike.congr_fun (h.pow_left n).eq x, hn, map_zero]

theorem dn_slice (hx : D x = 1) (n : ℕ) : dn D n (x^n) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dn_succ, Derivation.leibniz_pow, hx, smul_eq_mul, mul_one, map_nsmul,
      Nat.succ_sub_one, ih, Nat.factorial_succ, Nat.cast_mul, nsmul_eq_mul]

/-- An elementary slice lemma for locally nilpotent derivations. -/
theorem slice_le [CharZero F] (A B : Subalgebra K F)
    (hx : D x = 1) (hxa : x ∈ A) (hxb : x ∈ B)
    (hs : ∀ z ∈ A, Short D z) (hd : ∀ z ∈ A, D z ∈ A)
    (hc : ∀ z ∈ A, D z = 0 → z ∈ B) :
    A ≤ B := by
  intro z hz
  obtain ⟨n,hn⟩ := hs z hz
  induction n generalizing z with
  | zero =>
    rw [dn_zero] at hn
    rw [hn]
    exact B.zero_mem
  | succ n ih =>
    have ha (i : ℕ) : dn D i z ∈ A := by
      induction i with
      | zero => exact hz
      | succ i h => rw [dn_succ']; exact hd _ h
    let a : K := (n.factorial : K)⁻¹
    let g := a • (dn D n z * x^n)
    rw [dn_succ'] at hn
    have hz' : z - g ∈ B := by
      apply ih (A.sub_mem hz (A.smul_mem (A.mul_mem (ha n) (A.pow_mem hxa n)) a))
      rw [map_sub, map_smul, dn_mul_const _ _ hn, dn_slice hx, Algebra.smul_def,
        map_inv₀, map_natCast, mul_comm, mul_assoc, mul_inv_cancel₀, mul_one, sub_self]
      exact Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hg : g ∈ B := B.smul_mem (B.mul_mem (hc _ (ha _) hn) (B.pow_mem hxb n)) a
    simpa using B.add_mem hz' hg

end Short

open IntermediateField
variable {ι : Type}

theorem joint_const [Fintype ι] [DecidableEq ι] [IsAlgClosed K] [CharZero F] (x : ι → F)
    [FiniteDimensional (adjoin K (range x)) F]
    (D : ι → Derivation K F F) (hd : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (z : F) (hz : ∀ i, D i z = 0) :
    z ∈ adjoin K (range x) := by
  suffices h : IsAlgebraic K z from
    h.isIntegral.mem_intermediateField_of_minpoly_splits ((IsAlgClosed.splits _).map _)
  apply FieldDerivation.isAlgebraic_iff_deriv_zero.mpr
  intro d
  let d' : Derivation K F F := ∑ i, d (x i) • D i
  have hd' (y : F) : d' y = ∑ i, d (x i) * D i y := by
    change Derivation.coeFnAddMonoidHom (∑ i, d (x i) • D i) y = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have hzAlg : IsAlgebraic (adjoin K (range x)) z := Algebra.IsAlgebraic.isAlgebraic z
  have h : d z = d' z :=
    FieldDerivation.deriv_eq_of_isAlgebraic_adjoin hzAlg (by rintro _ ⟨i,rfl⟩; simp [hd',hd])
  rw [h, hd']
  simp [hz]

def joint (D : ι → Derivation K F F) (s : Finset ι) : Subalgebra K F where
  carrier := {y | (∀ i, Short (D i) y) ∧ (∀ i, i ∉ s → D i y = 0)}
  add_mem' hx hy := ⟨fun i => (hx.1 i).add (hy.1 i), fun i hi => by
    rw [map_add, hx.2 i hi, hy.2 i hi, add_zero]⟩
  mul_mem' hx hy := ⟨fun i => (hx.1 i).mul (hy.1 i), fun i hi => by
    rw [Derivation.leibniz, hx.2 i hi, hy.2 i hi, smul_zero, smul_zero, add_zero]⟩
  algebraMap_mem' _ :=
    ⟨fun i => short_of_killed ((D i).map_algebraMap _), fun i _ => (D i).map_algebraMap _⟩

theorem joint_mem [Fintype ι] [DecidableEq ι] [IsAlgClosed K] [CharZero F] (x : ι → F)
    [FiniteDimensional (adjoin K (range x)) F]
    (D : ι → Derivation K F F) (hd : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hc : ∀ i j, Commute ((D i).toLinearMap : End K F) (D j).toLinearMap)
    (z : F) (hz : ∀ i, Short (D i) z) :
    z ∈ adjoin K (range x) := by
  suffices h : ∀ s, joint D s ≤ (adjoin K (range x)).toSubalgebra from
    h Finset.univ ⟨hz, by simp⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y hy
    exact joint_const x D hd y (fun i => hy.2 i (by simp))
  | @insert j s _ ih =>
    refine slice_le _ _ (show D j (x j) = 1 by simp [hd]) ?_
      (subset_adjoin _ _ ⟨_,rfl⟩) (fun _ hy => hy.1 j) ?_ ?_
    · constructor
      · intro i
        refine ⟨2, ?_⟩
        rw [dn_succ, dn_one, hd]
        split
        · exact Derivation.map_one_eq_zero _
        · exact map_zero _
      · intro i hi
        rw [hd, ite_eq_right (fun h => hi (by rw [h]; simp))]
    · intro y hy
      refine ⟨fun i => (hy.1 i).der (hc i j), ?_⟩
      intro i hi
      rw [show D i (D j y) = D j (D i y) from DFunLike.congr_fun (hc i j).eq y, hy.2 i hi,
        map_zero]
    · intro y hy hy'
      apply ih
      refine ⟨hy.1, ?_⟩
      intro i hi
      by_cases he : i = j
      · rw [he, hy']
      · exact hy.2 i (by simpa [he])

/-- Clearing denominators from the base only, for repeated use.
Suppose B = K(s) with F/B finite and A a K-subalgebra containing s and t.
Every element y ∈ B(t) has a multiple in A with multiplier from K[s]. -/
public theorem clear_base {s t : Set F} [FiniteDimensional (adjoin K s) F]
    (A : Subalgebra K F) (hs : s ⊆ A) (ht : t ⊆ A)
    {z : F} (hz : z ∈ adjoin (adjoin K s) t) :
    ∃ p ∈ Algebra.adjoin K s, p ≠ 0 ∧ p * z ∈ A := by
  have hl := Algebra.adjoin_le hs
  change z ∈ (adjoin (adjoin K s) t).toSubalgebra at hz
  rw [adjoin_toSubalgebra_of_isAlgebraic (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨1, (Algebra.adjoin K s).one_mem, one_ne_zero, by rw [one_mul]; exact ht hx⟩
  | algebraMap x =>
    obtain ⟨r,hr,p,hp,h⟩ := mem_adjoin_iff_div.mp x.property
    change ∃ p ∈ _, p ≠ _ ∧ p * x.val ∈ A
    rw [h]
    by_cases h0 : p = 0
    · exact ⟨1, (Algebra.adjoin K s).one_mem, one_ne_zero, by simp [h0]⟩
    · exact ⟨p,hp,h0,by rw [mul_comm, div_mul_cancel₀ _ h0]; exact hl hr⟩
  | add x y _ _ ix iy =>
    obtain ⟨p,hp,hp0,hx⟩ := ix
    obtain ⟨q,hq,hq0,hy⟩ := iy
    refine ⟨p*q, (Algebra.adjoin K s).mul_mem hp hq, mul_ne_zero hp0 hq0, ?_⟩
    rw [mul_add, mul_assoc, mul_assoc, mul_left_comm p q x]
    exact A.add_mem (A.mul_mem (hl hq) hx) (A.mul_mem (hl hp) hy)
  | mul x y _ _ ix iy =>
    obtain ⟨p,hp,hp0,hx⟩ := ix
    obtain ⟨q,hq,hq0,hy⟩ := iy
    refine ⟨p*q, (Algebra.adjoin K s).mul_mem hp hq, mul_ne_zero hp0 hq0, ?_⟩
    rw [mul_mul_mul_comm]
    exact A.mul_mem hx hy

/-- Auxiliary also used to obtain a rational-linear primitive element. -/
public theorem full_colour {C V : Type} [Finite C] [AddCommGroup V] [Module ℚ V]
    (c : V → C) :
    ∃ i, Submodule.span ℚ {v | c v = i} = (⊤ : Submodule ℚ V) := by
  by_contra! h
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ h
  exact hx (c x) (Submodule.subset_span rfl)

public theorem finite_intermediate [FiniteDimensional K F] [CharZero K] :
    Finite (IntermediateField K F) :=
  Field.finite_intermediateField_of_exists_primitive_element _ _
    (Field.exists_primitive_element K F)

section

variable [CharZero K] [CharZero F]
variable {x : ι → F} [FiniteDimensional (adjoin K (range x)) F]

omit [CharZero K] in
theorem deriv_ext {D D' : Derivation K F F}
    (h : ∀ i, D (x i) = D' (x i)) : D = D' := by
  ext y
  apply FieldDerivation.deriv_eq_of_isAlgebraic_adjoin (s := range x)
    (Algebra.IsAlgebraic.isAlgebraic y)
  rintro _ ⟨i,rfl⟩
  exact h i

variable {D : (ι → ℚ) → Derivation K F F}
variable (hd : ∀ u i, D u (x i) = algebraMap K F (u i : K))

include hd
omit [CharZero K] in
theorem commuting (u v : ι → ℚ) :
    Commute ((D u).toLinearMap : End K F) (D v).toLinearMap := by
  have h : ⁅D u, D v⁆ = 0 := by
    apply deriv_ext (x := x)
    intro i
    rw [Derivation.commutator_apply, hd, hd, Derivation.map_algebraMap,
      Derivation.map_algebraMap, sub_self]
    rfl
  apply LinearMap.ext
  intro y
  have hy := DFunLike.congr_fun h y
  rw [Derivation.commutator_apply] at hy
  exact sub_eq_zero.mp hy

theorem short_span {s : Set (ι → ℚ)} {z : F}
    (h : ∀ u ∈ s, Short (D u) z)
    {u : ι → ℚ} (hu : u ∈ Submodule.span ℚ s) :
    Short (D u) z := by
  induction hu using Submodule.span_induction with
  | mem u hu => exact h u hu
  | zero =>
    have : D 0 = 0 :=
      deriv_ext (x := x) (fun i => by rw [hd, Pi.zero_apply, Rat.cast_zero, map_zero]; rfl)
    rw [this]
    exact short_of_killed rfl
  | add u v _ _ iu iv =>
    have : D (u+v) = D u + D v :=
      deriv_ext (x := x) (fun i => by rw [Derivation.add_apply, hd, hd, hd,
        Pi.add_apply, Rat.cast_add, map_add])
    rw [this]
    exact iu.add_der (commuting hd _ _) iv
  | smul q u _ iu =>
    have : D (q • u) = (q : K) • D u :=
      deriv_ext (x := x) (fun i => by rw [Derivation.smul_apply, hd, hd, Pi.smul_apply,
        smul_eq_mul, Rat.cast_mul, map_mul, Algebra.smul_def])
    rw [this]
    exact iu.smul_der _

omit [CharZero K] in
/-- Multiply into the locally nilpotent part for finitely many directions at once. -/
theorem clear_short {z : F} (s : Finset (ι → ℚ))
    (hz : ∀ u ∈ s, z ∈ adjoin (adjoin K (range x)) {w | D u w = 0}) :
    ∃ p ∈ Algebra.adjoin K (range x), p ≠ 0 ∧ ∀ u ∈ s, Short (D u) (p*z) := by
  have hs (u : ι → ℚ) : range x ⊆ shortAlgebra (D u) := by
    rintro _ ⟨i,rfl⟩
    change Short _ _
    refine ⟨2,?_⟩
    rw [dn_succ, dn_one, hd, Derivation.map_algebraMap]
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, (Algebra.adjoin K (range x)).one_mem, one_ne_zero, by simp⟩
  | @insert u s _ ih =>
    obtain ⟨p,hp,hp0,hpz⟩ := ih (fun v hv => hz v (Finset.mem_insert_of_mem hv))
    obtain ⟨q,hq,hq0,hqz⟩ := clear_base _ (hs u)
      (fun _ hw => short_of_killed hw) (hz u (Finset.mem_insert_self ..))
    refine ⟨p*q,(Algebra.adjoin K (range x)).mul_mem hp hq,mul_ne_zero hp0 hq0,?_⟩
    intro v hv
    rw [mul_assoc]
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Short.mul (Algebra.adjoin_le (hs v) hp) hqz
    · rw [mul_left_comm]
      exact Short.mul (Algebra.adjoin_le (hs v) hq) (hpz v hv)

variable [Fintype ι] [IsAlgClosed K]

theorem find_dir (t : ι) :
    ∃ u : ι → ℚ, u t ≠ 0 ∧ ∀ z, D u z = 0 → z ∈ adjoin K (range x) := by
  classical
  let B := adjoin K (range x)
  let c (u : ι → ℚ) := adjoin B {w | D u w = 0}
  have : Finite (IntermediateField B F) := finite_intermediate
  -- There is an intermediate field E arising for a spanning family.
  obtain ⟨E,hE⟩ := full_colour c
  obtain ⟨u,hu,hut⟩ : ∃ u, c u = E ∧ u t ≠ 0 := by
    by_contra! h
    have hall (u : ι → ℚ) : u t = 0 := by
      have hu : u ∈ Submodule.span ℚ {u | c u = E} := by rw [hE]; trivial
      induction hu using Submodule.span_induction with
      | mem _ hm => exact h _ hm
      | zero => rfl
      | add _ _ _ _ h₁ h₂ => rw [Pi.add_apply, h₁, h₂, add_zero]
      | smul _ _ _ h₁ => rw [Pi.smul_apply, h₁, smul_zero]
    exact one_ne_zero (hall (fun _ => 1))
  -- Take finite spanning s of such directions.
  obtain ⟨s,hss,hsp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℚ)
    {u | c u = E}).mp (by rw [hE]; exact Module.Finite.fg_top)
  refine ⟨u,hut, ?_⟩
  intro z hz
  have hz' : z ∈ E := hu ▸ (show z ∈ c u from subset_adjoin _ _ hz)
  obtain ⟨p,hp,hp0,hpz⟩ := clear_short hd (z := z) s (fun v hv =>
    show z ∈ c v from (show c v = E from hss hv).symm ▸ hz')
  -- Thus p*z is jointly short, hence belongs to B.
  have h : p * z ∈ B := by
    refine joint_mem x (fun i => D (fun j => if i = j then 1 else 0)) ?_
      (fun _ _ => commuting hd _ _) _ ?_
    · intro i j
      rw [hd]
      split <;> simp
    · intro i
      apply short_span hd (s := s) hpz
      rw [← hsp, hE]
      trivial
  have hle : Algebra.adjoin K (range x) ≤ B.toSubalgebra :=
    Algebra.adjoin_le (subset_adjoin _ _)
  rw [← inv_mul_cancel_left₀ hp0 z]
  exact B.mul_mem (B.inv_mem (hle hp)) h

omit hd in
/-- Given F finite over a rational function field in x, find a rational
direction (with chosen coordinate equal to 1) for which the constant field
is contained in the base rational function field. -/
public theorem good_direction (t : ι) (hx : AlgebraicIndependent K x) :
    ∃ (u : ι → ℚ) (δ : Derivation K F F), u t = 1 ∧
      (∀ i, δ (x i) = u i) ∧
      (∀ z, δ z = 0 → z ∈ adjoin K (range x)) := by
  choose d hd' using fun u : ι → ℚ => FieldDerivation.derivation_of_independent hx
    (fun i => algebraMap K F (u i : K))
  obtain ⟨u,hut,h⟩ := find_dir hd' t
  refine ⟨fun i => (u t)⁻¹ * u i, (u t : F)⁻¹ • d u, inv_mul_cancel₀ hut, ?_, ?_⟩
  · intro i
    rw [Derivation.smul_apply, smul_eq_mul, hd', map_ratCast, Rat.cast_mul, Rat.cast_inv]
  · intro z hz
    rw [Derivation.smul_apply, smul_eq_mul, mul_eq_zero] at hz
    exact h z (hz.resolve_left (inv_ne_zero (Rat.cast_ne_zero.mpr hut)))

end

end OAI.NumberTheory.Transcendence.MumfordTate.J.LW
