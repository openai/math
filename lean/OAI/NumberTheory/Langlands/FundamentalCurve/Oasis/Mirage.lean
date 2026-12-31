module

public import OAI.NumberTheory.Langlands.ED.Complexify
import OAI.NumberTheory.Langlands.ED.Width.WidthPolar
import Mathlib.LinearAlgebra.Dual.Lemmas

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Oasis

open ED Filter
open scoped Topology

variable {d : Type} [Finite d]
local notation "Mat" => Matrix d d ℂ

private lemma covers_all (V : Submodule ℂ Mat)
    (h : ∀ x : d → GaussRat, (Width.sq x).mat ∈ V) (M : Mat) :
    M ∈ V := by
  have wide (W : Width d) : W.mat ∈ V := by
    induction W using Width.sq_induction with
    | square x => exact h x
    | add U W a b => rw [Width.mat_add]; exact V.add_mem a b
    | neg U a => rw [Width.mat_neg]; exact V.neg_mem a
  by_contra n
  obtain ⟨f,fm,u⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  refine fm (congrFun ((Poly.linear f).ext_mat (Poly.const 0) ?_) M)
  intro W
  have i : f W.mat ∈ V.map f := ⟨_,wide W,rfl⟩
  rw [u] at i
  exact Submodule.mem_bot _ |>.mp i

lemma rect_tendsto {I : Type} {l : Filter I} {f : I → Mat → ℂ} {g : Mat → ℂ}
    (hf : ∀ i, Rect (f i)) (hg : Rect g)
    (h : ∀ W : Width d, Tendsto (fun i => f i W.mat) l (𝓝 (g W.mat))) (M : Mat) :
    Tendsto (fun i => f i M) l (𝓝 (g M)) := by
  let P (m : Mat) := Tendsto (fun i => f i m) l (𝓝 (g m))
  let B m := ∀ W : Width d, P (m + W.mat)
  let V : Submodule ℂ Mat :=
    { carrier := {x | ∀ m, B m → ∀ c : ℂ, B (m + c • x)}
      zero_mem' := by
        intro m i c
        simpa only [smul_zero,add_zero] using i
      add_mem' := by
        intro x y hx hy m i c
        rw [smul_add, ← add_assoc]
        exact hy _ (hx _ i c) c
      smul_mem' := by
        intro c x hx m i a
        rw [smul_smul]
        exact hx _ i _ }
  have q : M ∈ V := by
    refine covers_all V ?_ M
    intro x m hm c W
    rw [add_right_comm,Width.mat_sq]
    unfold P
    simp only [fun i => (hf i).aff, hg.aff]
    simp only [← Width.mat_sq, add_assoc, ← Width.mat_add]
    exact (hm W).add (tendsto_const_nhds.mul ((hm _).sub (hm W)))
  have z : B 0 := fun W => by rw [zero_add]; exact h W
  have i := q _ z 1 0
  rw [one_smul,zero_add,Width.mat_zero,add_zero] at i
  exact i

end OAI.NumberTheory.Langlands.FundamentalCurve.Oasis
