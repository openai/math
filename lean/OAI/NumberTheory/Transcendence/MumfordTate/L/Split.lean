module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Whole
public import OAI.NumberTheory.Transcendence.Shared.Matrix.BlockDiagonal
public import OAI.NumberTheory.Transcendence.Curves.Cover.Frame

import Mathlib.RingTheory.Artinian.Module
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Transcendence.MumfordTate.L.Denom
import OAI.NumberTheory.Transcendence.MumfordTate.L.ChartsAPI
import OAI.NumberTheory.Transcendence.MumfordTate.L.CuspDisk
import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex
import OAI.NumberTheory.Transcendence.Fields.TopAuto
import OAI.NumberTheory.Transcendence.Curves.Patching

/-!
# Splitting lemmas for separator actions

For splitting station matrices we want a cover frame adapted to a constant
(separator) acting on the entire cover. We give a general adaptation lemma
for all cover frames: they can be chosen to make multiplication by *every*
constant (element integral over the ground field) a constant matrix.

The key is to find lifts at an ordinary fiber, as for general frame
existence, but within a splitting under the constant algebra. This uses
semisimplicity.

Then to split further we are just confronted with a Galois-equivariant
eigenbasis problem. This file also gives this eigenbasis result.

The sheet chart factorization detects exact splitting of the formal matrices
(by archimedean series evaluation), so our `BlockTheorem` follows from the
whole-cover results `MatricesTheorem` and `WholeTheorem`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-! ## Aligned complements -/

section
variable {L : Type*} [Lattice L] [BoundedOrder L] [ComplementedLattice L] [IsModularLattice L]

lemma exists_disjoint_aligned {w : ℕ → L} (hw : Monotone w) (z : L) (n : ℕ) :
    ∃ h : L, Disjoint z h ∧ ∀ i ≤ n, w i ≤ z ⊔ (h ⊓ w i) := by
  suffices hs : ∀ k, ∃ h ≤ w k, Disjoint z h ∧ ∀ i < k, w i ≤ z ⊔ (h ⊓ w i) by
    obtain ⟨h, -, hd, hh⟩ := hs (n+1)
    exact ⟨h, hd, fun i hi => hh i (Nat.lt_succ_iff.mpr hi)⟩
  intro k
  induction k with
  | zero => exact ⟨⊥, bot_le, disjoint_bot_right, by simp⟩
  | succ k ih =>
    obtain ⟨h, hl, hd, hh⟩ := ih
    obtain ⟨y, hyd, he⟩ := IsModularLattice.exists_disjoint_and_sup_eq
      (show (z ⊔ h) ⊓ w k ≤ w k from inf_le_right)
    have yl : y ≤ w k := he ▸ le_sup_right
    have yd : Disjoint (z ⊔ h) y :=
      fun _ ha hy => hyd (le_inf ha (hy.trans yl)) hy
    refine ⟨h ⊔ y, (sup_le hl yl).trans (hw (Nat.le_succ k)),
      hd.disjoint_sup_right_of_disjoint_sup_left yd, fun i hi => ?_⟩
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hi
    · rw [inf_eq_left.mpr (sup_le hl yl), ← sup_assoc]
      exact he ▸ sup_le_sup_right inf_le_left _
    · exact (hh i hi).trans (sup_le_sup_left (inf_le_inf le_sup_left le_rfl) _)

end

/-! ## Frames adapted to constants -/

namespace Curves.Cover

open Polynomial LaurentSeries

variable {k : Type} [Field k] {L : Line k} (A : Cover L)

lemma mem_W_zero {a : A} (ha : IsIntegral k a) : a ∈ A.W 0 := by
  refine mem_W_iff.mpr ⟨ha.tower_top, ?_⟩
  intro K _ ι e p
  obtain ⟨f, hf, h⟩ := ha
  rw [neg_zero, zero_mul]
  refine Initial.bound_root (hf.map (p.val.toRingHom.comp (algebraMap k A))) rfl ?_ ?_
  · intro i _
    rw [mul_zero, coeff_map, RingHom.comp_apply, Sol.coe_toRingHom, Sol.commutes]
    exact hasOrder_C _
  · rw [eval_map, ← Sol.coe_toRingHom, ← hom_eval₂, h, map_zero]

/-- Constants. -/
def constants : Subalgebra k A where
  __ := A.W 0
  one_mem' := A.one_mem_W
  mul_mem' ha hb := mul_mem_W ha hb
  algebraMap_mem' _ := mem_W_zero A isIntegral_algebraMap

instance [CharZero k] : Module.Finite k A.constants := A.finite_W 0

instance [CharZero k] : IsSemisimpleRing A.constants :=
  haveI := A.reduced
  haveI : IsReduced A.constants :=
    isReduced_of_injective A.constants.val Subtype.val_injective
  haveI : IsArtinianRing A.constants := isArtinian_of_tower k inferInstance
  IsArtinianRing.isSemisimpleRing_of_isReduced _

/-- Finite filtered lifts of specialization within a common splitting
under constants. -/
lemma exists_filtered_lifts [CharZero k] {x : k} (hx : L.d.eval x ≠ 0) (n : ℕ) :
    ∃ H : Submodule A.constants A, Set.InjOn (Eval.eval A hx) H ∧
      ∀ i : ℕ, i ≤ n → ∀ a ∈ A.W i,
        ∃ b ∈ A.W i, b ∈ H ∧ Eval.eval A hx b = Eval.eval A hx a := by
  let z : Submodule A.constants A := {
    __ := LinearMap.ker (Eval.eval A hx)
    smul_mem' := by
      intro c a ha
      change Eval.eval A hx ((c:A) * a) = 0
      obtain ⟨b, rfl⟩ := Eval.kernel A hx ha
      rw [mul_smul_comm, Eval.eval_poly_smul]
      simp }
  let w (i : ℕ) : Submodule A.constants A := {
    __ := A.W i
    smul_mem' := by
      intro c a ha
      have hc : (c : A) ∈ A.W 0 := c.prop
      change (c:A) * a ∈ A.W i
      simpa using mul_mem_W hc ha }
  have wm : Monotone w := fun _ _ h => A.W_mono (Int.ofNat_le.mpr h)
  obtain ⟨H, hd, hh⟩ := exists_disjoint_aligned wm z n
  refine ⟨H, ?_, fun i hi a ha => ?_⟩
  · intro a ha b hb e
    refine sub_eq_zero.mp (Submodule.disjoint_def.mp hd _ ?_ (H.sub_mem ha hb))
    change Eval.eval A hx _ = 0
    rw [map_sub, e, sub_self]
  · obtain ⟨c, hc, b, hb, rfl⟩ := Submodule.mem_sup.mp (hh i hi ha)
    change Eval.eval A hx c = 0 at hc
    exact ⟨b, hb.2, hb.1, by rw [map_add, hc, zero_add]⟩

open Matrix

/-- We can choose a frame in which multiplication by *every* constant
has a constant matrix. -/
lemma exists_frame_adapted [CharZero k] {I : Type} [Fintype I] [DecidableEq I]
    (hI : Fintype.card I = A.deg) :
    ∃ F : A.Frame I, ∀ c : A, IsIntegral k c →
      ∃ S : Matrix I I k, S.map (algebraMap k L.R) = Algebra.leftMulMatrix F.toBasis c := by
  -- As in exists_frame_mem: cheap basis in an ordinary fiber.
  obtain ⟨x, hx⟩ : ∃ x, L.d.eval x ≠ 0 := by
    by_contra! h
    have : Infinite k := Infinite.of_injective _ Nat.cast_injective
    exact L.ne (Polynomial.funext fun x => by simp [h])
  let E := Eval.eval A hx
  have hall : Submodule.span k (⋃ n : ℕ, E '' (A.W n)) = ⊤ := by
    refine top_unique fun v _ => Submodule.subset_span ?_
    obtain ⟨n, a, ha, rfl⟩ := Eval.exists_lift A hx v
    exact Set.mem_iUnion.mpr ⟨n, a, ha, rfl⟩
  obtain ⟨b, w, hb, hmin⟩ := exists_basis_weighted (I := I) _ hall (by simpa)
  -- Lift using the common splitting.
  obtain ⟨H, hinj, hl⟩ := A.exists_filtered_lifts hx (Finset.univ.sup w)
  have he (i : I) : ∃ g ∈ A.W (w i), g ∈ H ∧ E g = b i := by
    obtain ⟨a, ha, he⟩ := hb i
    rw [← he]
    exact hl _ (Finset.le_sup (Finset.mem_univ i)) a ha
  choose g hw hg he using he
  obtain ⟨F, hF, -⟩ := frame_of_specialization hx g w hI hw (by
    intro n a ha
    refine ⟨b.repr (E a), hmin n _ ⟨a, ha, rfl⟩, Eval.kernel A hx ?_⟩
    change E _ = _
    simp [he])
  rw [← funext hF] at hg he

  -- Thus constants act on the frame as on the special fiber.
  refine ⟨F, fun c hc => ?_⟩
  let S := Matrix.of fun i j => b.repr (E (c * F j)) i
  refine ⟨S, ?_⟩
  ext i j
  have hm : c * F j = ∑ k, S k j • F k := by
    refine hinj (H.smul_mem (⟨c, A.mem_W_zero hc⟩ : A.constants) (hg j))
      (H.sum_mem fun k _ => H.smul_of_tower_mem _ (hg k)) ?_
    change E (c * F j) = E _
    simp [he, S]
  rw [Algebra.leftMulMatrix_eq_repr_mul, F.coe_toBasis, hm]
  simp_rw [← IsScalarTower.algebraMap_smul (R := k) L.R]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  simp [Finsupp.single_apply]

end Curves.Cover

namespace MumfordTate.L.Eigen

/-!
## Equivariant eigenbasis

Given: rational matrix, complex eigenbasis with blocks of equal size
indexed by distinct algebraic eigenvalues. Want: eigenbasis over qbar,
with Galois group literally permuting the blocks.

Simply split a single rectangular set of rational columns into their
unique eigencomponents; generically the components form a basis.
-/

open Matrix
variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

local notation "B" => I × U

section
variable {K : Type} [CommRing K]

/-- Eigen condition for columns indexed by pairs. -/
def eigen (S : Matrix B B K) (η : U → K) (X : Matrix B B K) : Prop :=
  S * X = X * diagonal (η ∘ Prod.snd)

/-- Sum-columns incidence matrix. -/
def merge (I U : Type) [DecidableEq I] (K : Type) [CommRing K] : Matrix (I × U) I K :=
  (1 : Matrix I I K).submatrix Prod.fst id

/-- Eigen condition in diagonal coordinates with prescribed totals. -/
def distribute (z : Matrix B I K) : Matrix B B K :=
  of fun i j => if i.2 = j.2 then z i j.1 else 0

omit [DecidableEq U] in
lemma merge_apply (X : Matrix B B K) (i j) :
    (X * merge I U K) i j = ∑ u : U, X i (j,u) := by
  simp [mul_apply, merge, Fintype.sum_prod_type_right, one_apply]

lemma distribute_merge (z : Matrix B I K) :
    distribute z * merge I U K = z := by
  ext i j; simp [merge_apply, distribute]

lemma commute_diagonal_iff [IsDomain K] {η : U → K} (hi : Function.Injective η)
    {X : Matrix B B K} :
    diagonal (η ∘ Prod.snd) * X = X * diagonal (η ∘ Prod.snd) ↔
      (∀ i j : B, i.2 ≠ j.2 → X i j = 0) := by
  constructor
  · intro e i j h
    have := congrArg (fun M => M i j) e
    simp only [diagonal_mul, mul_diagonal, Function.comp_apply] at this
    rw [mul_comm (X i j), mul_eq_mul_right_iff] at this
    exact this.resolve_left (hi.ne h)
  · intro h
    ext i j
    simp only [diagonal_mul, mul_diagonal, Function.comp_apply]
    by_cases hi : i.2 = j.2
    · rw [hi, mul_comm]
    · simp [h _ _ hi]

lemma distribute_eq {X : Matrix B B K}
    (h : ∀ i j : B, i.2 ≠ j.2 → X i j = 0) :
    distribute (X * merge I U K) = X := by
  ext i j
  rw [distribute, of_apply, merge_apply]
  split
  next hi =>
    rw [Fintype.sum_eq_single j.2]
    intro u hu
    exact h _ _ (hi.symm ▸ hu.symm)
  next hi => exact (h _ _ hi).symm

/-- Split from rectangular columns. `E` changes to diagonal coordinates. -/
def scatter (E : GL B K) (z : Matrix B I K) : Matrix B B K :=
  E⁻¹.val * distribute (E.val * z)

variable {η : U → K} {S : Matrix (I × U) (I × U) K} {E : GL (I × U) K}

lemma scatter_merge (E : GL B K) (z : Matrix B I K) :
    scatter E z * merge I U K = z := by
  rw [scatter, Matrix.mul_assoc, distribute_merge, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

lemma scatter_hit (E : GL B K) :
    scatter E (E⁻¹.val * merge I U K) = E⁻¹.val := by
  rw [scatter, ← Matrix.mul_assoc, Units.mul_inv, distribute_eq, Matrix.mul_one]
  intro i j h
  exact one_apply_ne (fun e => h (congrArg Prod.snd e))

variable [IsDomain K] (hi : Function.Injective η)
  (h : diagonal (η ∘ Prod.snd) * E.val = E.val * S)
include hi h

lemma eigen_iff (X : Matrix B B K) :
    eigen S η X ↔ (∀ i j : B, i.2 ≠ j.2 → (E.val * X) i j = 0) := by
  rw [← commute_diagonal_iff hi, ← mul_assoc, h, mul_assoc, mul_assoc]
  exact E.isUnit.mul_right_inj.symm

lemma scatter_eigen (z : Matrix B I K) : eigen S η (scatter E z) := by
  rw [eigen_iff hi h, scatter, ← mul_assoc, Units.mul_inv, one_mul]
  exact fun i j hij => ite_eq_right hij

lemma scatter_eq {X : Matrix B B K} (hx : eigen S η X) :
    scatter E (X * merge I U K) = X := by
  rw [scatter, ← Matrix.mul_assoc E.val, distribute_eq ((eigen_iff hi h X).mp hx),
    ← mul_assoc, Units.inv_mul, one_mul]

end

/-- Generic rational columns work. -/
lemma exists_scatter_unit (E : GL B ℂ) :
    ∃ z : Matrix B I ℚ, IsUnit (scatter E (z.map (algebraMap ℚ ℂ))) := by
  let Z : Matrix B I (MvPolynomial (B × I) ℂ) :=
    of fun i j => MvPolynomial.X (i,j)
  let W := E⁻¹.val.map MvPolynomial.C * distribute (E.val.map MvPolynomial.C * Z)
  have hw (x : B × I → ℂ) : MvPolynomial.eval x W.det =
      (scatter E (of fun i j => x (i,j))).det := by
    rw [RingHom.map_det]
    apply congrArg det
    ext
    simp [W, mul_apply, Z, scatter, distribute, apply_ite (MvPolynomial.eval x)]
  simp only [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  by_contra! hf
  have hd : W.det = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap ℚ ℂ))
      (fun _ => Set.infinite_range_of_injective (algebraMap ℚ ℂ).injective)
    intro x hx
    rw [hw, map_zero]
    choose y hy using fun i => hx i trivial
    have he : (of fun i j => x (i,j)) =
        (of fun i j => y (i,j)).map (algebraMap ℚ ℂ) := ext fun i j => (hy (i,j)).symm
    rw [he]
    exact hf (of fun i j => y (i,j))
  specialize hw (Function.uncurry (E⁻¹.val * merge I U ℂ))
  change _ = (scatter E (E⁻¹.val * merge I U ℂ)).det at hw
  rw [hd, map_zero, scatter_hit] at hw
  exact ((isUnit_iff_isUnit_det _).mp E⁻¹.isUnit).ne_zero hw.symm

lemma scatter_galois {S : Matrix B B ℚ} {η : U → ℂ} (hi : Function.Injective η)
    {E : GL B ℂ} (h : diagonal (η ∘ Prod.snd) * E.val = E.val * S.map (algebraMap ℚ ℂ))
    (z : Matrix B I ℚ) (σ : Gal(ℂ/ℚ)) (e : Equiv.Perm U) (he : ∀ u, η (e u) = σ (η u)) :
    let X := scatter E (z.map (algebraMap ℚ ℂ))
    ∀ i j u, σ (X i (j,u)) = X i (j,e u) := by
  intro X
  let Y := of fun (i j : B) => σ (X i (j.1,e.symm j.2))
  have hy : eigen (S.map (algebraMap ℚ ℂ)) η Y := by
    ext i j
    have hx : eigen _ _ X := scatter_eigen hi h _
    have := congrArg (fun M => σ (M i (j.1,e.symm j.2))) hx
    rw [mul_diagonal]
    simp only [mul_diagonal] at this
    simpa only [Y, mul_apply, map_apply, of_apply, Function.comp_apply, map_sum, map_mul,
      σ.commutes, ← he, e.apply_symm_apply] using this
  have hz : Y * merge I U ℂ = z.map (algebraMap ℚ ℂ) := by
    ext i j
    have hx : X * merge I U ℂ = z.map (algebraMap ℚ ℂ) := scatter_merge _ _
    rw [merge_apply, ← Equiv.sum_comp e]
    simp only [Y, of_apply, e.symm_apply_apply, ← map_sum, ← merge_apply, hx,
      map_apply, σ.commutes]
  have hxy : X = Y := by simpa only [hz] using scatter_eq hi h hy
  intro i j u
  simpa [Y] using congrArg (fun M => M i (j,e u)) hxy.symm


lemma equivariant_eigenbasis (S : Matrix B B ℚ) (η : U → qbar)
    (hi : Function.Injective η) (E : GL B ℂ)
    (h : diagonal (fun i => (η i.2:ℂ)) * E.val = E.val * S.map (algebraMap ℚ ℂ)) :
    ∃ Q : GL B qbar,
      eigen (S.map (algebraMap ℚ qbar)) η Q.val ∧
      ∀ (σ : GQ) (e : U → U), (∀ u, η (e u) = σ (η u)) →
        ∀ i j u, σ (Q.val i (j,u)) = Q.val i (j,e u) := by
  obtain ⟨z, hz⟩ := exists_scatter_unit E
  let X := scatter E (z.map (algebraMap ℚ ℂ))
  have hi' : Function.Injective (fun u => (η u:ℂ)) := Subtype.val_injective.comp hi

  have mem (i j) : X i j ∈ qbar := by
    rw [← Fields.fixed_iff_mem]
    intro σ
    exact scatter_galois hi' h z (σ.restrictScalars ℚ) (.refl _)
      (fun u => (σ.commutes (η u)).symm) i j.1 j.2
  let Q : Matrix B B qbar := of fun i j => ⟨X i j, mem i j⟩
  let f := algebraMap qbar ℂ
  have hQ : Q.map f = X := rfl
  have hu : IsUnit Q := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← map_ne_zero_iff _ f.injective,
      RingHom.map_det]
    exact ((isUnit_iff_isUnit_det X).mp hz).ne_zero
  refine ⟨hu.unit, ?_, ?_⟩
  · have hs : (S.map (algebraMap ℚ qbar)).map f = S.map (algebraMap ℚ ℂ) :=
      ext fun i j => (IsScalarTower.algebraMap_apply ℚ qbar ℂ _).symm
    rw [IsUnit.unit_spec, eigen, ← (map_injective f.injective).eq_iff,
      Matrix.map_mul, Matrix.map_mul, hs, hQ, diagonal_map (map_zero f)]
    exact scatter_eigen hi' h _
  · rw [IsUnit.unit_spec]
    intro σ e he i j u
    obtain ⟨τ, ht⟩ := Fields.exists_extend_qbar σ
    have he' : Function.Injective e := fun _ _ huv =>
      hi (σ.injective (by rw [← he, ← he, huv]))
    apply Subtype.ext
    rw [← ht]
    exact scatter_galois hi' h z τ (.ofBijective e (Finite.injective_iff_bijective.mp he'))
      (fun v => (congrArg Subtype.val (he v)).trans (ht _).symm) i j u

end MumfordTate.L.Eigen

namespace MumfordTate.L

open Matrix Curves
open scoped PowerSeries LaurentSeries

lemma eq_blockDiagonal {I J U R : Type*} [DecidableEq U] [Zero R]
    (A : Matrix (I × U) (J × U) R)
    (h : ∀ i j, i.2 ≠ j.2 → A i j = 0) :
    A = blockDiagonal A.blockDiag := by
  ext ⟨i,u⟩ ⟨j,v⟩
  rw [blockDiagonal_apply']
  split
  · subst v; rfl
  · exact h _ _ ‹_›

lemma exists_glBlockDiagonal {I U R : Type*} [DecidableEq I] [Fintype I]
    [DecidableEq U] [Fintype U] [CommRing R] (A : GL (I × U) R)
    (h : ∀ i j, i.2 ≠ j.2 → A.val i j = 0) :
    ∃ a, A = glBlockDiagonal a := by
  have hu := A.isUnit
  rw [isUnit_iff_isUnit_det, eq_blockDiagonal _ h, det_blockDiagonal,
    IsUnit.prod_iff] at hu
  have hi (u) : IsUnit (A.val.blockDiag u) := (isUnit_iff_isUnit_det _).mpr (hu u (by simp))
  exact ⟨fun u => (hi u).unit, Units.ext (eq_blockDiagonal _ h)⟩

/-- Change of frame on series matrices by constant invertible matrix. -/
def reframe {I R : Type*} [Fintype I] [CommRing R] [DecidableEq I]
    (A : Matrix I I R⟦X⟧) (Q : GL I R) : Matrix I I R⟦X⟧ :=
  Q⁻¹.val.map PowerSeries.C * A * Q.val.map PowerSeries.C

lemma map_reframe {I R S : Type*} [Fintype I] [DecidableEq I] [CommRing R] [CommRing S]
    (A : Matrix I I R⟦X⟧) (Q : GL I R) (f : R →+* S) :
    (reframe A Q).map (PowerSeries.map f) =
      reframe (A.map (PowerSeries.map f)) (GeneralLinearGroup.map f Q) := by
  rw [reframe, reframe, Matrix.map_mul, Matrix.map_mul, ← map_inv]
  congr 2
  all_goals ext; simp only [map_apply, PowerSeries.map_C]; rfl

/-! ## Splitting charts -/

open LaurentSeries in
lemma Base.ps_zero_of_cusp (B : Base) (s : ℂ⟦X⟧)
    (h : ∀ (x : B.plane) (p : Path B.anchor x), B.InCusp p →
      HasSum (fun n => PowerSeries.coeff n s * (x:ℂ)^n) 0) :
    s = 0 := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  refine Represents.unique (f := fun _ => 0) ?_ ?_ B.cuspR_pos

  · intro z hz hl
    let x : B.plane := ⟨z, B.plane_of_cusp (norm_pos_iff.mpr hz) hl.le⟩
    obtain ⟨p,hp⟩ := Base.exists_inCusp (x := x) hl
    rw [hasSumAt_coe]; exact h x p hp
  · rw [map_zero]; exact fun _ _ _ => HasSumAt.zero

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  {C : Core T F} {n : ℕ}

lemma Charts.Valid.blocks {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
    {X : Charts C n (I × U)} (h : X.Valid) (Q : GL (I × U) ℂ)
    (hm : ∀ p s, (X.move p s).2 = s.2)
    (hc : ∀ {x} (p : πpath C.anchor x) i j,
      i.2 ≠ j.2 → (X.chart p * Q).val i j = 0) :
    ∃ Y : U → Charts C n I,
      (∀ u, (Y u).Valid) ∧
      (∀ u s, (Y u).label s = X.label (s,u)) ∧
      ∀ r, reframe (X.D r) Q = blockDiagonal (fun u => (Y u).D r) := by
  choose chart hchart using fun {x} (p : πpath C.anchor x) =>
    exists_glBlockDiagonal _ (hc p)
  let g (u) (p) (s) := (X.move p (s,u)).1
  have hg u p s : (g u p s, u) = X.move p (s,u) :=
    Prod.ext rfl (hm p (s,u)).symm
  have gin u p : Function.Injective (g u p) :=
    fun s t he => congrArg Prod.fst (show (s,u) = (t,u) from
      (X.move p).injective (by rw [← hg, ← hg, he]))
  let Y (u) : Charts C n I :=
    ⟨fun s => X.label (s,u),
     fun p => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (gin u p)),
     fun p => chart p u,
     fun r => (reframe (X.D r) Q).blockDiag u⟩

  have ha {x} (p : πpath C.anchor x) r :
      Q⁻¹.val * X.along p r * Q.val = blockDiagonal fun u => (Y u).along p r := by
    have hp : X.projector r = blockDiagonal fun u => (Y u).projector r := by
      simp only [Charts.projector, blockDiagonal_diagonal]; rfl
    unfold Charts.along
    rw [hp, ← mul_assoc, ← mul_assoc, mul_assoc,
      ← Units.val_mul, ← _root_.mul_inv_rev, ← Units.val_mul, hchart,
      glBlockDiagonal_inv_val, glBlockDiagonal_val, ← blockDiagonal_mul, ← blockDiagonal_mul]
  have hs (r) (x : C.plane) (p : Path C.anchor x) (hp : C.InCusp p) i j :
      (Charts.seriesEval (C.ne_zero x)).rel (reframe (X.D r) Q i j)
        (blockDiagonal (fun u => (Y u).along (.mk p) r) i j) := by
    let d := Charts.seriesEval (C.ne_zero x)
    rw [← ha, reframe]
    simp only [mul_apply, map_apply]
    exact d.sum fun k _ => d.mul (d.sum fun l _ =>
      d.mul (d.algebraMap _) (h.cusp_all r p hp l k)) (d.algebraMap _)

  refine ⟨Y, fun u => ?_, fun _ _ => rfl, fun r => eq_blockDiagonal _ ?_⟩
  · have hcu {x} (p : πpath C.anchor x) s i :
        ((Y u).chart p).val s i = (X.chart p * Q).val (s,u) (i,u) := by
      rw [hchart, glBlockDiagonal_val, blockDiagonal_apply_eq]
    have hm' (p) (s) : ((Y u).move p s, u) = X.move p (s,u) := hg u p s
    constructor
    · intro p s
      simp only [show (Y u).label = fun s => X.label (s,u) from rfl, hm', h.mon]
    · intro p x q s i
      simp only [hcu, Units.val_mul, mul_apply, hm', h.trans]
    · intro x p s i
      simp only [hcu, Units.val_mul, mul_apply]
      exact Finset.analyticAt_fun_sum _ fun k _ =>
        (h.analytic p (s,u) k).mul analyticAt_const
    · intro r
      refine ⟨1, one_pos, fun x _ p hp i j => ?_⟩
      have := hs r x p hp (i,u) (j,u)
      rw [blockDiagonal_apply_eq] at this
      exact this
  · intro i j hij
    apply C.ps_zero_of_cusp
    intro x p hp
    have := hs r x p hp i j
    rw [blockDiagonal_apply, ite_eq_right hij] at this
    exact this

/-! ## Label-block splitting -/

open Polynomial in
lemma Base.Along.eval_constant {B : Base} {A : Cover B.line} {x y : B.plane}
    {p : Path x y} {s : B.Fiber A x} {s' : B.Fiber A y}
    (h : B.Along A p s s') (a : A) (ha : IsIntegral ℚ a) :
    s'.val a = s.val a := by
  obtain ⟨q, -⟩ := h
  have hc : IsPreconnected (Set.range fun t => q t a) :=
    isPreconnected_range ((Sol.continuous_apply a).comp q.continuous)
  obtain ⟨r, hr, hz⟩ := ha
  have hf : (Set.range fun t => q t a).Finite := by
    apply (r.map (algebraMap ℚ ℂ)).roots.toFinset.finite_toSet.subset
    rintro _ ⟨t, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (hr.map _).ne_zero, IsRoot, eval_map]
    have e := hom_eval₂ r (algebraMap ℚ A) (q t).toRingHom a
    rw [hz, map_zero, Subsingleton.elim (_root_.RingHom.comp ..) (algebraMap ℚ ℂ)] at e
    exact e.symm
  exact (hc.isDiscrete_iff_subsingleton.mp hf.isDiscrete)
    (show s'.val a ∈ _ from ⟨1, by simp⟩) ⟨0, by simp⟩

namespace Level

variable [NeZero n] {ρ : GQ →* GL T ZHat} (l : Level C ρ n)

/-- Number the sheets according to labels. -/
def numbering : Both T F n ≃ C.Sheet l.A :=
  ((Equiv.ofBijective _ l.bijective).trans (Equiv.sumArrowEquivProdArrow ..)).symm

lemma label_numbering (s) : l.mark.label (l.numbering s) = Sum.elim s.1 s.2 :=
  (Equiv.ofBijective _ l.bijective).apply_symm_apply _

lemma top_numbering (s) : l.mark.top (l.numbering s) = s.2 := by
  funext; simp [Mark.top, label_numbering]

lemma card_both : Fintype.card (Both T F n) = l.A.deg := by
  rw [Fintype.card_congr l.numbering]
  exact l.A.card_fiber (mt (C.line.mem_poles ..).mpr C.anchor.property)

local notation "J" => Both T F n

lemma chart_sep {b : l.A.Frame J} {X : Charts C n J}
    (hw : Whole l.mark b l.numbering X) {S : Matrix J J ℚ}
    (hS : S.map (algebraMap ℚ C.line.R) = Algebra.leftMulMatrix b.toBasis l.separator)
    {x} (p : πpath C.anchor x) :
    diagonal (fun i => (l.η i.2 : ℂ)) * (X.chart p).val =
      (X.chart p).val * S.map (algebraMap ℚ ℂ) := by
  induction p with | mk p =>
  obtain ⟨e, he, hb⟩ := hw.track p
  ext i j
  have hi : (l.η i.2 : ℂ) = (e i).val l.separator := by
    rw [(he i).eval_constant _ l.integral, l.separates, l.top_numbering]
  have hs (k) : b.repr (l.separator * b j) k = algebraMap ℚ C.line.R (S k j) := by
    simpa [Algebra.leftMulMatrix_eq_repr_mul] using congrArg (fun M => M k j) hS.symm
  rw [diagonal_mul, hi, hb, ← map_mul, ← b.sum_repr (l.separator * b j),
    map_sum, mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hs, IsScalarTower.algebraMap_smul, Sol.map_smul, hb, map_apply, mul_comm]

end Level


/-- Extend the series to algebraic coefficients and reframe by Q. -/
def transform {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℚ⟦X⟧) (Q : GL I qbar) :=
  reframe (A.map (PowerSeries.map (algebraMap ℚ qbar))) Q

section

variable {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℚ⟦X⟧) (Q : GL I qbar)

lemma map_transform {K : Type} [Field K] [Algebra ℚ K] (f : qbar →+* K) :
    (transform A Q).map (PowerSeries.map f) =
      reframe (A.map (PowerSeries.map (algebraMap ℚ K))) (GeneralLinearGroup.map f Q) := by
  rw [transform, map_reframe]
  congr 1
  ext i j n
  simp only [map_apply, PowerSeries.coeff_map]
  exact DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ qbar)) _) _

lemma transform_self (f : qbar →+* qbar) (e : I → I) (he : Function.Injective e)
    (h : ∀ i j, f (Q.val i j) = Q.val i (e j)) :
    (transform A Q).map (PowerSeries.map f) = (transform A Q).submatrix e e := by
  let P := GeneralLinearGroup.map f Q
  have hp : P.val = Q.val.submatrix id e := ext h
  have hq : P⁻¹.val = Q⁻¹.val.submatrix e id := by
    apply P.isUnit.mul_right_inj.mp
    rw [Units.mul_inv, hp, ← submatrix_mul _ _ _ _ _ (Finite.injective_iff_bijective.mp he),
      Units.mul_inv, submatrix_id_id]
  rw [map_transform, reframe, hp, hq]
  rfl

lemma transform_split :
    A.map (PowerSeries.map (algebraMap ℚ qbar)) * Q.val.map PowerSeries.C =
      Q.val.map PowerSeries.C * transform A Q := by
  rw [transform, reframe, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, Units.mul_inv,
    Matrix.map_one _ (map_zero _) (map_one _), one_mul]

open LaurentSeries in
lemma transform_denom (h : ∀ i j, PSDenom (A i j)) (i j) :
    HasDenom (transform A Q i j : qbar⸨X⸩) := by
  simp only [transform, reframe, mul_apply, map_apply, map_sum, map_mul,
    HahnSeries.ofPowerSeries_C, ← mapHom_coe]
  exact .sum fun k _ => .mul (.sum fun l _ => .mul (.C _) ((h l k).hasDenom.mapHom _)) (.C _)

end

lemma Level.exists_split [NeZero n] {ρ : GQ →* GL T ZHat} (l : Level C ρ n)
    [WholeTheorem] [MatricesTheorem] : Nonempty (Split l) := by
  -- Adapt and take whole charts
  obtain ⟨b, hb⟩ := l.A.exists_frame_adapted l.card_both
  obtain ⟨S, hS⟩ := hb _ l.integral
  obtain ⟨X, hw⟩ := WholeTheorem.charts l.mark b l.numbering

  -- Spectral splitting
  obtain ⟨Q, he, hg⟩ := Eigen.equivariant_eigenbasis S l.η l.η_injective
    (X.chart (.refl _)) (l.chart_sep hw hS _)
  let f := algebraMap qbar ℂ
  let qc := GeneralLinearGroup.map f Q
  let d := diagonal fun i : Both T F n => f (l.η i.2)
  have hec : S.map (algebraMap ℚ ℂ) * qc.val = qc.val * d := by
    have hs : (S.map (algebraMap ℚ qbar)).map f = S.map (algebraMap ℚ ℂ) :=
      ext fun i j => (IsScalarTower.algebraMap_apply ℚ qbar ℂ _).symm
    change _ * Q.val.map f = Q.val.map f * _
    rw [← hs, ← Matrix.map_mul, he, Matrix.map_mul, diagonal_map (map_zero f)]
    rfl
  have htop (s) : X.top s = s.2 := by
    funext; simp [Charts.top, hw.label, l.label_numbering]

  -- Get charts of blocks and transfer the splitting of formal matrices
  obtain ⟨Y, hv, hl, hd⟩ := hw.valid.blocks qc
    (fun p s => by simpa only [htop] using hw.valid.top_move p s)
    (by
      intro x p
      rw [← Eigen.commute_diagonal_iff (f.injective.comp l.η_injective)]
      rw [Units.val_mul, ← mul_assoc, show diagonal (((⇑f) ∘ l.η) ∘ Prod.snd) = d from rfl]
      have e : d * _ = _ := l.chart_sep hw hS p
      rw [e, mul_assoc, hec, mul_assoc])
  let M (r) := transform (l.mark.D b r) Q
  let D (u r) := (M r).blockDiag u
  have hm (r) : (M r).map (PowerSeries.map f) = blockDiagonal fun u => (Y u).D r := by
    rw [map_transform, hw.arch, hd]
  have ha u r : (D u r).map (PowerSeries.map f) = (Y u).D r := by
    change ((M r).map (PowerSeries.map f)).blockDiag u = _
    rw [hm, blockDiag_blockDiagonal]
  have hbd (r) : M r = blockDiagonal fun u => D u r := by
    apply map_injective (PowerSeries.map_injective f f.injective)
    beta_reduce
    rw [hm, blockDiagonal_map _ _ (map_zero _)]
    simp_rw [ha]

  refine ⟨{
    D := D
    denom := ?_
    galois := ?_
    charts := Y
    valid := hv
    arch := ha
    label := fun u s => by rw [hl, hw.label, l.label_numbering]
    b := b
    S := S
    Q := Q
    separator := hS
    eigen := he
    split := fun r => by rw [← hbd]; exact transform_split _ _
  }⟩
  · have hr := MatricesTheorem.regular l.mark b
    obtain ⟨c,hc,H⟩ := LaurentSeries.HasDenom.common
      (fun rij : ZMod n × Both T F n × Both T F n =>
        transform_denom _ Q (hr.denom rij.1) rij.2.1 rij.2.2)
    refine ⟨c,hc,fun u r i j k => ?_⟩
    have hei : (qbar.algebra' : Algebra ℤ qbar) = Ring.toIntAlgebra qbar := Subsingleton.elim ..
    rw [hei]
    have h := H (r, (i,u), (j,u)) k
    simp at h
    exact h
  · intro σ u r
    have hi : Function.Injective (labAct ρ σ (n := n)) :=
      fun _ _ h => l.η_injective (σ.injective (by rw [← l.η_eqv, ← l.η_eqv, h]))
    let e : Both T F n → Both T F n := Prod.map id (labAct ρ σ)
    have h : (M r).map (PowerSeries.map σ.toRingHom) = (M r).submatrix e e :=
      transform_self _ Q _ e (Prod.map_injective.mpr ⟨Function.injective_id, hi⟩)
        (fun i j => hg σ _ (l.η_eqv σ) i j.1 j.2)
    exact congrArg (fun M => M.blockDiag u) h

theorem BlockTheorem.assemblyStep [WholeTheorem] [MatricesTheorem] : BlockTheorem where
  supply l := l.exists_split

end MumfordTate.L
end OAI.NumberTheory.Transcendence
