module

public import OAI.NumberTheory.Langlands.LatticeModifications.Transpose
public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Euler

/-!
# Interface: fixed-point matrix laws on correspondences

Cf. `cyc:loc`. Separates pure manipulations with the matrices from their construction
and computation in intersection theory. Only `loc` on homogeneous correspondences is
of interest. Extending to arbitrary operations is noncanonical in general; a general
operation need not have finite degree support.
-/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {u v w : List (Step n E)}

open Step
variable [BM (Space k)] [Biv (Space k)]

variable (p k n E) in
class CorrMatrix where
  mat {u v : List (Step n E)} :
    Corr p k u v →ₗ[ℚ] Matrix (Idxs v) (Idxs u) (Fix.Frac n E ℚ)

variable [CorrMatrix p k n E]

/-- Fixed-point matrix of a homogeneous correspondence. -/
def Corr.loc : Corr p k u v →ₗ[ℚ] Matrix (Idxs v) (Idxs u) (Fix.Frac n E ℚ) :=
  CorrMatrix.mat

lemma Corr.loc_cast {s : List (Step n E)} (h : u = s) (h' : v = w)
    (α : Corr p k u v) (a : Idxs u) (b : Idxs v) :
    Corr.loc (Corr.cast h h' α) (Idxs.cast h' b) (Idxs.cast h a) = Corr.loc α b a := by
  subst s w
  rfl

open Corr

variable (p k n E) in
class CorrMatrixLaws [ChainOrientation p k n E] : Prop where
  inj {u v : List (Step n E)} {α β : Corr p k u v} {i : ℤ}
    (ha : α.HasDegree i) (hb : β.HasDegree i) :
    loc α = loc β → α = β
  loc_id (u : List (Step n E)) :
    loc (Corr.id p k u) = 1
  loc_thenCorr {u v w : List (Step n E)} {α : Corr p k u v} {β : Corr p k v w} {i j : ℤ}
    (ha : α.HasDegree i) (hb : β.HasDegree j) :
    loc (thenCorr α β) = loc β * loc α
  loc_right {u v w : List (Step n E)} {α : Corr p k u v} {i : ℤ}
    (ha : α.HasDegree i) (a : Idxs u) (b : Idxs v) (c d : Idxs w) :
    loc (Corr.right w α) (Idxs.join _ _ (b,d)) (Idxs.join _ _ (a,c)) =
      if d = c then loc α b a else 0
  loc_left {u v w : List (Step n E)} {α : Corr p k u v} {i : ℤ}
    (ha : α.HasDegree i) (a : Idxs u) (b : Idxs v) (c d : Idxs w) :
    loc (Corr.left w α) (Idxs.join _ _ (d,b)) (Idxs.join _ _ (c,a)) =
      if d = c then loc α b a else 0

  loc_transpose {u v : List (Step n E)} {α : Corr p k u v} {i : ℤ}
    (ha : α.HasDegree i) (a : Idxs u) (b : Idxs v) :
    loc (transpose α) a b =
      loc α b a * Fix.total (Fix.z ℚ) a / Fix.total (Fix.z ℚ) b

namespace Corr
export CorrMatrixLaws (loc_id loc_thenCorr loc_right loc_left loc_transpose)

variable [ChainOrientation p k n E] [CorrMatrixLaws p k n E]

private lemma sum_aux {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] {R : Type} [CommSemiring R]
    (e : I × J ≃ K) (f g : K → R) (x : I → R) (y : J → R) (i : I) (j : J)
    (hf : ∀ i' j', f (e (i',j')) = if j' = j then x i' else 0)
    (hg : ∀ i' j', g (e (i',j')) = if i = i' then y j' else 0) :
    ∑ k, g k * f k = x i * y j := by
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp [hf, hg, mul_comm]

lemma loc_tensor {s : List (Step n E)} {α : Corr p k u v} {β : Corr p k s w}
    {i j : ℤ} (ha : α.HasDegree i) (hb : β.HasDegree j)
    (a : Idxs u) (b : Idxs v) (c : Idxs s) (d : Idxs w) :
    loc (tensor α β) (Idxs.join _ _ (b,d)) (Idxs.join _ _ (a,c)) =
      loc α b a * loc β d c := by
  rw [tensor_apply, loc_thenCorr (right_degree ha) (left_degree hb), Matrix.mul_apply]
  exact sum_aux (Idxs.join v s) _ _ (fun a' => loc α a' a) (loc β d)
    b c (fun _ _ => loc_right ha ..) (fun _ _ => loc_left hb ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Corr
