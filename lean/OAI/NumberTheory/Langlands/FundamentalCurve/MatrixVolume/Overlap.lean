module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Frame
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Hidden.HiddenLimit

/-! Enhanced overlap via iterated hidden-slot limits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


open Hidden

lemma bump_hidden (D : Sq n ι) (B : Rect n ι κ) (i : ι) (a s : ℝ) :
    bump a (hidden a D B) (.inl i) s = hidden a (bump a D i s) B := by
  classical
  ext (j|j) (k|k) : 1 <;> simp [bump,hidden,attach,single]

lemma hidden_sub_pad (D : Sq n ι) (B : Rect n ι κ) (a : ℝ) (x) :
    hidden a D B - sqr (Sum.elim x 0) = hidden a (D - sqr x) B := by
  ext (j|j) (k|k) : 1 <;> simp [hidden,attach,sqr]

lemma bump_sub (D E : Sq n ι) (i : ι) (a s : ℝ) :
    bump a (D-E) i s = bump a D i s - E := by
  unfold bump
  abel

lemma delete_sub_sqr (D : Sq n ι) (i) (x) :
    delete (D - sqr x) i = delete D i - sqr (fun j => x j.val) := rfl

namespace Laws

variable [Fintype ι] (L : Laws A a V) {s : ℝ}
include L

private lemma limit_delta (hd : Herm A D) (hx : Column A x) (i : ι) (s : ℝ) :
    Tendsto (fun k => V.delta a (hidden a D (copies x k (N k))) (.inl i) s)
      u (𝓝 (V.delta a (D - sqr x) i s)) := by
  simp only [Volume.delta, bump_hidden, bump_sub]
  exact (limit_hidden L hx (hd.bump ..)).sub (limit_hidden L hx hd)

private lemma one_hidden [Fintype κ] (hd : Herm A D) (i : ι)
    {B : Rect n ι κ} (hB : Over A B) (hy : Column A y) (hs : 0 < s) :
    V.delta a (hidden a D B) (.inl i) s + V.delta a (D - sqr y) i s ≤
      V.delta a D i s + s * V.v (hidden a (delete (D - sqr y) i) (cut B i)) := by
  classical
  let E := hidden a (delete D i) (cut B i)
  have he : Herm A E := (hd.delete i).attach (fun _ _ => hB ..) herm_base
  let z : Without i ⊕ κ → Mat n := Sum.elim (fun j => y j.val) 0
  have hz : Column A z := Column.pad (fun _ => hy _)
  rw [delete_sub_sqr, ← hidden_sub_pad]
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.add (L.limit_delta hd hy i s))
    (tendsto_const_nhds.add ((limit_hidden L hz he).const_mul s)) ?_
  refine Eventually.of_forall fun k => ?_
  have h := L.overlap hd i B _ hB (over hy k (N k)) hs
  have hpad : pad (cut (copies y k (N k)) i) = copies z k (N k) := by
    ext (j|j) l : 1
    · rfl
    · simp [pad,copies,z]
  rw [hpad] at h
  exact h

/-- Enhanced overlap inequality on matrices of the same size. -/
theorem enhanced (hd : Herm A D) (i : ι)
    (hx : Column A x) (hy : Column A y) (hs : 0 < s) :
    V.delta a (D - sqr x) i s + V.delta a (D - sqr y) i s ≤
      V.delta a D i s + s * V.v (delete (D - sqr y - sqr x) i) := by
  classical
  have hx' : Column A (fun j : Without i => x j.val) := fun _ => hx _
  rw [delete_sub_sqr]
  refine le_of_tendsto_of_tendsto ((L.limit_delta hd hx i s).add tendsto_const_nhds)
    (tendsto_const_nhds.add ((limit_hidden L hx' ((hd.sub hy.sqr).delete i)).const_mul s)) ?_
  exact Eventually.of_forall fun k => L.one_hidden hd i (over hx k (N k)) hy hs

theorem twice (hd : Herm A D) (i : ι) (hx : Column A x) (hs : 0 < s) :
    2 * V.delta a (D - sqr x) i s ≤
      V.delta a D i s + s * V.v (delete (D - sqr x - sqr x) i) := by
  simpa only [two_mul] using L.enhanced hd i hx hx hs

end Laws
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
