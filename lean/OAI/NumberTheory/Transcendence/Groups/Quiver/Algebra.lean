module

public import OAI.NumberTheory.Transcendence.Groups.Quiver.Slice
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
public import Mathlib.LinearAlgebra.FreeAlgebra

/-!
# Shift algebra

An operator with coefficients in the shift algebra satisfying the unit and
tensor constraints. The algebra is commutative. Under countable coverage it
has at most countable rank.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Cardinal
open scoped Kronecker

section

variable {K R m n p : Type*} [CommRing K] [Ring R] [Algebra K R] [Fintype n]

lemma map_lin_mul_left (L : R →ₗ[K] K) (f : Matrix n p K) (A : Matrix m n R) :
    (A * f.map (algebraMap K R)).map L = A.map L * f := by
  ext
  simp [Matrix.mul_apply, ← Algebra.commutes, ← Algebra.smul_def, mul_comm (G := K)]

lemma map_lin_mul_right (L : R →ₗ[K] K) (f : Matrix m n K) (A : Matrix n p R) :
    (f.map (algebraMap K R) * A).map L = f * A.map L := by
  ext
  simp [Matrix.mul_apply, ← Algebra.smul_def]

end

namespace TensorQuiver.Coherent

variable {V : Type*} {Q : TensorQuiver V} (h : Q.Coherent)

/-- Shift algebra. -/
def shiftAlg : Subalgebra ℂ (Module.End ℂ Q.ops) :=
  Algebra.adjoin ℂ {x | ∃ v i j, h.shift v i j = x}

-- Name this one to help instance search.
instance : Ring h.shiftAlg := Subalgebra.toRing (R := ℂ) (A := Module.End ℂ Q.ops) h.shiftAlg

lemma shift_mem (v : V) (i j : Q.d v) : h.shift v i j ∈ h.shiftAlg :=
  Algebra.subset_adjoin ⟨v, i, j, rfl⟩

instance : IsMulCommutative h.shiftAlg := by
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨_, _, _, rfl⟩ _ ⟨_, _, _, rfl⟩
  exact fun _ => h.commute_shift ..

/-- The shift matrix at a vertex. -/
def smat (v : V) : Matrix (Q.d v) (Q.d v) h.shiftAlg :=
  of fun i j => ⟨h.shift v i j, h.shift_mem v i j⟩

lemma smat_unit : h.smat Q.unit = 1 := by
  obtain ⟨_⟩ := h.unit_unique
  ext1 i j
  obtain rfl := Subsingleton.elim i j
  rw [Matrix.one_apply_eq]
  exact Subtype.ext (h.shift_unit i i)

/-- Separating linear forms on shift algebra. -/
def coeff (g : Q.ops) (w : V) (k l : Q.d w) : h.shiftAlg →ₗ[ℂ] ℂ where
  toFun x := (x.val g).val w k l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma smat_coeff (g : Q.ops) (v w : V) (k l : Q.d w) :
    (h.smat v).map (h.coeff g w k l) = (h.shift w k l g).val v :=
  Matrix.ext fun i j => h.shift_exchange g v w i j k l

lemma smat_kronecker_coeff (g : Q.ops) (u v w : V) (k l : Q.d w) :
    (h.smat u ⊗ₖ h.smat v).map (h.coeff g w k l) = h.pair (h.shift w k l g) u v := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  change (((h.shift u i i') * h.shift v j j') g).val w k l = _
  rw [(h.commute_shift ..).eq, Module.End.mul_apply, double_shift]

lemma coeff_ext {m n : Type*} {X Y : Matrix m n h.shiftAlg}
    (he : ∀ g w k l, X.map (h.coeff g w k l) = Y.map (h.coeff g w k l)) :
    X = Y :=
  Matrix.ext fun i j => Subtype.ext (LinearMap.ext fun g => Subtype.ext (funext fun w =>
    Matrix.ext fun k l => congrFun (congrFun (he g w k l) i) j))

lemma smat_comm {u v : V} {f : Matrix (Q.d v) (Q.d u) ℂ} (hf : Q.Intertwines u v f) :
    h.smat v * f.map (algebraMap ℂ _) = f.map (algebraMap ℂ _) * h.smat u := by
  apply h.coeff_ext
  intro g w k l
  rw [map_lin_mul_left, map_lin_mul_right, smat_coeff, smat_coeff]
  exact (hf.sq _).symm

lemma smat_prod (u v : V) :
    h.smat (Q.prod u v) * (Q.incl u v).map (algebraMap ℂ _) =
      (Q.incl u v).map (algebraMap ℂ _) * (h.smat u ⊗ₖ h.smat v) := by
  apply h.coeff_ext
  intro g w k l
  rw [map_lin_mul_left, map_lin_mul_right, smat_coeff, smat_kronecker_coeff]
  exact (h.pair_sq _ _ _).symm

lemma smat_via_embedding {u v : V} {f : Matrix (Q.d v) (Q.d u) ℂ}
    {p : Matrix (Q.d u) (Q.d v) ℂ} (hf : Q.Intertwines u v f) (hp : p * f = 1) :
    h.smat u = p.map (algebraMap ℂ _) * (h.smat v * f.map (algebraMap ℂ _)) := by
  rw [h.smat_comm hf, ← Matrix.mul_assoc, ← Matrix.map_mul, hp]
  simp

lemma shift_via_embedding {u v : V} {f : Matrix (Q.d v) (Q.d u) ℂ}
    (hf : Q.Intertwines u v f) (hi : Function.Injective f.mulVec)
    {S : Subalgebra ℂ (Module.End ℂ Q.ops)} (hv : ∀ i j, h.shift v i j ∈ S) (i j) :
    h.shift u i j ∈ S := by
  obtain ⟨p, hp⟩ := minj_iff_leftInverse.mp hi
  let T := S.comap h.shiftAlg.val
  change h.smat u i j ∈ T
  rw [h.smat_via_embedding hf hp]
  simp only [Matrix.mul_apply, map_apply]
  exact sum_mem fun x _ => T.mul_mem (T.algebraMap_mem _) (sum_mem fun y _ =>
    T.mul_mem (hv x y) (T.algebraMap_mem _))

lemma rank_shiftAlg (hc : Q.CountablyCovered) : Module.rank ℂ h.shiftAlg ≤ ℵ₀ := by
  obtain ⟨s, hs, he⟩ := hc
  let shifts : (Σ v : s, Q.d v × Q.d v) → Module.End ℂ Q.ops :=
    fun ⟨v, i, j⟩ => h.shift v i j
  have eq : h.shiftAlg = Algebra.adjoin ℂ (Set.range shifts) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
    · rintro _ ⟨u, i, j, rfl⟩
      obtain ⟨v, hv, f, hf, hi⟩ := he u
      change h.shift u i j ∈ Algebra.adjoin ℂ (Set.range shifts)
      refine h.shift_via_embedding hf hi (fun a b => ?_) i j
      exact Algebra.subset_adjoin ⟨⟨⟨v, hv⟩, a, b⟩, rfl⟩
    · rintro _ ⟨⟨v, i, j⟩, rfl⟩
      exact h.shift_mem v i j
  have := hs.to_subtype
  have := (Set.countable_range shifts).to_subtype
  rw [eq]
  exact (Algebra.rank_adjoin_le (R := ℂ) (Set.range shifts)).trans
    (max_le mk_le_aleph0 le_rfl)

end TensorQuiver.Coherent
end OAI.NumberTheory.Transcendence.Groups
