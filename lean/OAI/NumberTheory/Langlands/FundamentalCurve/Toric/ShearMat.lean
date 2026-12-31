module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Reach
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Paid

/-!
# Matrix of a shear
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open OC Filter
open scoped Topology

variable {F : Type} [Field F]

lemma selector_rank {I J K : Type} [Fintype I] [Fintype J] [DecidableEq K]
    (u : I → K) (v : J → K) (h : Function.Injective u) (k : ∀ i, ∃ j, v j = u i) :
    (Matrix.of (fun i j => if v j = u i then (1:F) else 0)).rank = Fintype.card I := by
  classical
  choose f hf using k
  let A := Matrix.of (fun i j => if v j = u i then (1:F) else 0)
  have idm : A.submatrix id f = 1 := by
    ext i j
    simp [A, hf, h.eq_iff, Matrix.one_apply, eq_comm]
  refine le_antisymm (Matrix.rank_le_card_height A) ?_
  rw [← Matrix.rank_one (R := F) (n := I), ← idm]
  exact Matrix.rank_submatrix_le ..

variable {s : Scale} {w A D : ℝ}

def xpos (U j p q : ℕ) := p*j + q*(U-j)

def shearM (s : Scale) (A w D : ℝ) (p q : ℕ) :
    Mat (plane s A w) (plane s w D) F :=
  fun i => Matrix.of fun k j =>
    if (j.1.val,j.2.val) = (k.2.val + xpos (wid s i w) k.1.val p q,k.1.val) then 1 else 0

variable {p q m : ℕ}

lemma map_shearM {K : Type} [Field K] (σ : F →+* K) :
    Mat.map (shearM s A w D p q) σ = shearM s A w D p q := by
  apply Mat.ext
  simp [Mat.map, shearM, apply_ite σ]

lemma paid_shearM [NumberField F] :
    Paid (shearM (F := F) s A w D p q) 0 := by
  refine paid_one rfl ?_
  intro v i y x
  rw [shearM, Matrix.of_apply]
  split <;> simp

lemma width_shear (hw : 0 ≤ w) (hd : 0 ≤ D) (h : A = D + m*w) :
    ∀ᶠ i in s.U, wid s i A = wid s i D + m * wid s i w := by
  filter_upwards [wid_mul_nat s hw m, wid_add s hd (mul_nonneg (Nat.cast_nonneg m) hw)]
    with i eq sum
  rw [h, sum, eq]

lemma xpos_le (hp : p ≤ m) (hq : q ≤ m) {j U : ℕ} (h : j ≤ U) :
    xpos U j p q ≤ m*U :=
  (Nat.add_le_add (Nat.mul_le_mul_right j hp)
    (Nat.mul_le_mul_right (U-j) hq)).trans_eq
    (by rw [← Nat.mul_add, Nat.add_sub_of_le h])

lemma rank_shearM (hw : 0 ≤ w) (hd : 0 ≤ D) (h : A = D + m*w)
    (hp : p ≤ m) (hq : q ≤ m) :
    ∀ᶠ i in s.U, (shearM (F := F) s A w D p q i).rank =
      Fintype.card ((plane s w D).basis i) := by
  filter_upwards [width_shear (s := s) hw hd h] with i eq
  refine selector_rank
    (fun k : (plane s w D).basis i => (k.2.val + xpos (wid s i w) k.1.val p q, k.1.val))
    (fun j : (plane s A w).basis i => (j.1.val, j.2.val)) ?_ ?_
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    have : i = i' := Fin.ext h2
    subst i'
    have : j = j' := Fin.ext (Nat.add_right_cancel h1)
    subst j'; rfl
  · rintro ⟨u,v⟩
    refine ⟨(⟨_,?_⟩,u),rfl⟩
    exact lt_of_lt_of_eq (add_lt_add_of_lt_of_le v.isLt (xpos_le hp hq u.isLt.le)) eq.symm

lemma reach_shearM (hw : 0 ≤ w) (b c : ℝ) :
    Reach (shearM (F := F) s A w D p q)
      (pairTrack (mark s A b) (mark s w c))
      (pairTrack (mark s w ((p-q)*b + c)) (mark s D b))
      (b*q*w) := by
  refine reach_lim _ ((wid_tends s hw).const_mul (b*q)) ?_
  refine .of_forall fun i j k h => ?_
  rw [shearM, Matrix.of_apply] at h
  split at h
  · rename_i e
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    unfold pairTrack mark
    rw [e1,e2,xpos]
    push_cast [k.1.isLt.le]
    apply le_of_eq
    ring
  · contradiction
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
