module

public import OAI.NumberTheory.Transcendence.Groups.RSys.TensorIso
public import OAI.NumberTheory.Transcendence.Groups.RSys.IntersectionDefs
import OAI.NumberTheory.Transcendence.Groups.RSys.Entry
import OAI.NumberTheory.Transcendence.Groups.RSys.TannakaPoint

/-!
# Period rings as coordinate rings

In a category of systems where comparisons are generic, comparison entries
give actual coordinates on the (possibly pro-)comparison torsor. Precisely,
the period ring represents the functor of tensor isomorphisms; we give the
universal tensor isomorphism and prove the universal property against any
commutative test algebra over `K`. Of course inclusion of the ring in ℂ
corresponds to complex comparison. The identification commutes with
restriction to tensor subcategories.

Idea: a tensor isomorphism satisfies all relations of the torsor for each
individual object (`TannakaPoint`). All period ring elements are comparison
entries, and each compatibility involves only finitely many objects; take
their direct sum.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Pred

open Matrix

-- Speed up synthesis on concrete subalgebras and intermediate fields.
attribute [local instance 1500] Subalgebra.algebra' IntermediateField.instAlgebraSubtypeMem
attribute [local instance 1501] Subalgebra.algebra

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (p : Pred K I)
variable {R : Type*} [CommRing R] [Algebra ℚ R] [Algebra K R]

/-- Comparison over the period ring, defined by the actual entries. -/
def periodComparison : p.ComparisonIso p.periodRing where
  atObj X hx := overAlg (matrixAlg_le_periodRing hx)
  unit _ := by
    refine Units.ext (Matrix.ext fun i j => Subtype.ext ?_)
    change (1 : Matrix Unit Unit ℂ) i j = ↑((1 : Matrix Unit Unit p.periodRing) i j)
    simp
  tens X Y hx hy hxy := rfl
  natural {_ _ _ _ _ _ X Y f} hf hx hy := by
    have h := p.comparisonIso.natural hf hx hy
    have inj := show Function.Injective p.periodRing.val from Subtype.val_injective
    apply Matrix.map_injective inj
    have e : (((Coordinates.betti K I).read p.periodRing X Y f).map p.periodRing.val) =
        (Coordinates.betti K I).read ℂ X Y f :=
      (Coordinates.betti K I).map_read _ _ _ _ (p.periodRing.val.restrictScalars ℚ)
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, Coordinates.map_read, e]
    exact h

/-- Specialization by a point of the period ring. -/
def periodSpecialize (φ : p.periodRing →ₐ[K] R) : p.ComparisonIso R :=
  p.periodComparison.post φ

lemma periodSpecialize_apply (φ : p.periodRing →ₐ[K] R)
    {X : RSys K I n} (hx : p X) (i j : n) :
    (p.periodSpecialize φ).atObj X hx i j = φ ⟨X.P i j, mem_periodRing hx i j⟩ := rfl

lemma post_periodSpecialize {S : Type*} [CommRing S] [Algebra ℚ S] [Algebra K S]
    (φ : p.periodRing →ₐ[K] R) (ψ : R →ₐ[K] S) :
    (p.periodSpecialize φ).post ψ = p.periodSpecialize (ψ.comp φ) :=
  p.periodComparison.post_post φ ψ

lemma restrict_periodSpecialize {q : Pred K I} (h : q ≤ p) (φ : p.periodRing →ₐ[K] R) :
    (p.periodSpecialize φ).restrict h =
      q.periodSpecialize (φ.comp (Subalgebra.inclusion (periodRing_mono h))) := by
  refine TensorIso.ext fun X hx => Units.ext (Matrix.ext fun i j => ?_)
  simp only [TensorIso.restrict_atObj, periodSpecialize_apply]
  rfl

lemma periodSpecialize_val :
    p.periodSpecialize p.periodRing.val = p.comparisonIso := by
  refine TensorIso.ext fun X hx => Units.ext (Matrix.ext fun i j => ?_)
  rw [periodSpecialize_apply]
  rfl

variable {p}

/-- Entries lift to elements of the period ring, and exhaust it. -/
lemma TensorClosed.exists_entry (hp : p.TensorClosed) (z : p.periodRing) :
    ∃ (n : FI) (X : RSys K I n) (hx : p X) (i j : n),
      p.periodComparison.atObj X hx i j = z := by
  obtain ⟨n, X, hx, i, j, h⟩ := hp.entry z.property
  exact ⟨n, X, hx, i, j, Subtype.ext h⟩

lemma TensorClosed.injective_periodSpecialize (hp : p.TensorClosed) :
    Function.Injective (p.periodSpecialize (R := R)) := by
  intro φ ψ h
  refine AlgHom.ext (fun z => ?_)
  obtain ⟨n, X, hx, i, j, rfl⟩ := hp.exists_entry z
  exact congrArg (fun τ : p.ComparisonIso R => τ.atObj X hx i j) h

namespace GenericCategory

open MvPolynomial

variable (hp : p.GenericCategory) (τ : p.ComparisonIso R)
variable {A : RSys K I n} {B : RSys K I m}

include hp

private lemma transfer (ha : p A) (f g : MvPolynomial (Bool × n × n) K)
    (h : aeval (glEntries A.P) f = aeval (glEntries A.P) g) :
    aeval (glEntries (τ.atObj A ha)) f = aeval (glEntries (τ.atObj A ha)) g := by
  have hu := τ.atObj_mem_modelPoints hp.toTensorClosed ha
  rw [Coordinates.deRham_locus, ← hp.generic ha, modelPoints_zClosureOver] at hu
  rw [← sub_eq_zero, ← map_sub]
  apply hu
  rintro _ rfl
  rw [map_sub, h, sub_self]

private lemma transfer_eq (ha : p A) (hb : p B) (i j : n) (k l : m)
    (h : A.P i j = B.P k l) :
    τ.atObj A ha i j = τ.atObj B hb k l := by
  have ht := hp.transfer τ (hp.sum ha hb)
    (X (false,.inl i,.inl j)) (X (false,.inr k,.inr l))
  rw [τ.atObj_sum ha hb] at ht
  simp only [aeval_X] at ht
  exact ht h

private lemma sp_value (z : p.periodRing) :
    ∃ y, ∀ {n : Type} [DecidableEq n] [Fintype n]
      (A : RSys K I n) (ha : p A) (i j : n), z.val = A.P i j → y = τ.atObj A ha i j := by
  obtain ⟨m, B, hb, k, l, rfl⟩ := hp.toTensorClosed.exists_entry z
  exact ⟨_, fun A ha i j e => hp.transfer_eq τ hb ha k l i j e⟩

private lemma transfer_add {l : Type} [DecidableEq l] [Fintype l] {D : RSys K I l}
    (hd : p D) (ha : p A) (hb : p B)
    (d d' : l) (i j : n) (k k' : m) (h : D.P d d' = A.P i j + B.P k k') :
    τ.atObj D hd d d' = τ.atObj A ha i j + τ.atObj B hb k k' := by
  have ht := hp.transfer τ (hp.sum hd (hp.sum ha hb))
    (X (false,.inl d,.inl d')) (X (false,.inr (.inl i),.inr (.inl j)) +
      X (false,.inr (.inr k),.inr (.inr k')))
  rw [τ.atObj_sum hd (hp.sum ha hb), τ.atObj_sum ha hb] at ht
  simp only [aeval_X, map_add] at ht
  exact ht h

/-- The period ring represents the functor of tensor isomorphisms. -/
theorem bijective_periodSpecialize : Function.Bijective (p.periodSpecialize (R := R)) := by
  refine ⟨hp.toTensorClosed.injective_periodSpecialize, fun τ => ?_⟩
  choose f hf using hp.sp_value τ
  have hconst (c : K) : f (algebraMap K p.periodRing c) = algebraMap K R c := by
    obtain ⟨n, A, ha, i, j, e⟩ := hp.toTensorClosed.entry (p.periodRing.algebraMap_mem c)
    rw [hf _ A ha i j e.symm]
    have h := hp.transfer τ ha (X (false,i,j)) (C c)
    simp only [aeval_X, aeval_C] at h
    exact h e
  have hadd (x y : p.periodRing) : f (x+y) = f x + f y := by
    obtain ⟨n, A, ha, i, j, ex⟩ := hp.toTensorClosed.entry x.property
    obtain ⟨m, B, hb, k, k', ey⟩ := hp.toTensorClosed.entry y.property
    obtain ⟨l, D, hd, d, d', e⟩ := hp.toTensorClosed.entry (x+y).property
    rw [hf (x+y) D hd d d' e.symm, hf x A ha i j ex.symm, hf y B hb k k' ey.symm]
    exact hp.transfer_add τ hd ha hb d d' i j k k' (by rw [ex, ey]; exact e)
  have hmul (x y : p.periodRing) : f (x*y) = f x * f y := by
    obtain ⟨n, A, ha, i, j, ex⟩ := hp.toTensorClosed.entry x.property
    obtain ⟨m, B, hb, k, k', ey⟩ := hp.toTensorClosed.entry y.property
    have e : (x*y).val = (A.tens B).P (i,k) (j,k') := by
      change x.val * y.val = _
      rw [← ex, ← ey]
      rfl
    rw [hf _ _ (hp.tens ha hb) _ _ e, hf x A ha i j ex.symm, hf y B hb k k' ey.symm,
      τ.tens A B ha hb]
    rfl
  let g : p.periodRing →ₐ[K] R :=
    { toFun := f
      map_add' := hadd
      map_mul' := hmul
      map_zero' := by simpa using hconst 0
      map_one' := by simpa using hconst 1
      commutes' := hconst }
  refine ⟨g, TensorIso.ext fun A ha => Units.ext (Matrix.ext fun i j => ?_)⟩
  rw [periodSpecialize_apply]
  exact hf _ A ha i j rfl


end GenericCategory
end OAI.NumberTheory.Transcendence.Groups.RSys.Pred
