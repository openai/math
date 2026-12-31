module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Chords

/-!
# Operations on jets

Restrict scalars to ℚp. We record when an operation is a matrix
over the jet algebra: require it commutes with K and t.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands.Sen.CC Module Module.End Matrix

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {d : Type}
  (D : Dynamics p d)

local notation "S" => Jet D.K
local notation "V" J:max => d → S J
local notation "t" => Jet.t D.K
local notation "Q" => ℚ_[p]

def op (J : ℕ) : End Q (V J) :=
  (D.D J).restrictScalars Q

variable (J : ℕ)

theorem eig (i : ℤ) :
    (op D J).eigenspace i = ((D.D J).eigenspace i).restrictScalars Q := by
  ext x
  simp [op, Int.cast_smul_eq_zsmul]

theorem spanned :
    (⨆ i : ℤ, (op D J).eigenspace i) = ⊤ ↔ (⨆ i : ℤ, (D.D J).eigenspace i) = ⊤ := by
  simp_rw [eig, ← Submodule.restrictScalars_iSup, Submodule.restrictScalars_eq_top_iff]

def left (a : S J) : End Q (V J) :=
  a • (1 : End Q (V J))

lemma left_t (x : V J) :
    op D J (left D J (t J) x) = left D J (t J) (op D J x) + left D J (t J) x :=
  D.t_smul _ _

lemma left_base (c : D.K) (x : V J) :
    op D J (left D J (algebraMap _ _ c) x) =
    left D J (algebraMap _ _ c) (op D J x) := by
  change D.D J (algebraMap _ (S J) c • x) = algebraMap _ (S J) c • D.D J x
  rw [algebraMap_smul, algebraMap_smul, map_smul]

theorem exists_mat [Fintype d] (f : End Q (V J))
    (hk : ∀ (c : D.K) x, f (left D J (algebraMap _ _ c) x) =
      left D J (algebraMap _ _ c) (f x))
    (ht : ∀ x, f (left D J (t J) x) = left D J (t J) (f x)) :
    ∃ R : Matrix d d (S J), ∀ x, R *ᵥ x = f x := by
  classical
  have hs (a : S J) : ∀ x, f (a • x) = a • f x := by
    have ha : a ∈ Algebra.adjoin D.K {t J} := by rw [Jet.adjoin_t]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rw [Set.mem_singleton_iff.mp ha]
      exact ht
    | algebraMap c => exact hk c
    | add _ _ _ _ ih jh =>
      intro x
      rw [add_smul, map_add, ih, jh, add_smul]
    | mul _ _ _ _ ih jh =>
      intro x
      rw [mul_smul, ih, jh, mul_smul]
  let f' : End (S J) (V J) := { f with map_smul' := hs }
  obtain ⟨R,hR⟩ := Matrix.toLin'.surjective f'
  exact ⟨R, fun x => by rw [← Matrix.toLin'_apply, hR]; rfl⟩

variable {J} {I : ℕ} (h : I ≤ J)

def down : (V J) →ₗ[Q] (V I) :=
  .pi fun i => (Jet.res D.K h).toLinearMap.restrictScalars Q ∘ₗ LinearMap.proj i

lemma down_op (x : V J) :
    op D I (down D h x) = down D h (op D J x) :=
  D.res h x

lemma down_onto : Function.Surjective (down D h) := by
  intro y
  choose x hx using fun i => Jet.res_surjective D.K h (y i)
  exact ⟨x, funext hx⟩

lemma survives [Fintype d] (R : Matrix d d (S J)) (f : End Q (V I))
    (hn : f ≠ 0) (hd : ∀ x, f (down D h x) = down D h (R *ᵥ x)) :
    R.map (Jet.res D.K h) ≠ 0 := by
  intro hz
  apply hn
  ext y i
  obtain ⟨x,rfl⟩ := down_onto D h y
  rw [hd]
  change Jet.res D.K h (∑ j, R i j * x j) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_mul]
  change R.map (Jet.res D.K h) i j * _ = _
  rw [hz, Matrix.zero_apply, zero_mul]

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
