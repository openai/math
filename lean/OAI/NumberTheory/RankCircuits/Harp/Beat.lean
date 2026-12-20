/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Carry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

open ScaleSeq Stencil MatTrop
variable {g : Scale} {r : Row} {t : ℝˢ} {X Y : z.Z.Pt}
  {Z : Pin → z.Z.Pt} {L : Loss z.Z}
  {v : Cols} {q : ℝˢ} {T : Pick z.E} {s : Stencil} {x y : Vec}

namespace Recital

variable {z} (a : z.Recital g r t X)

private theorem aim_smul (x : Vec) (s : ℝˢ) (b i) :
    aim (s • x) b i = s * aim x b i := by standardize; rw [Matrix.mulVec_smul]; rfl

private theorem aim_add (x y : Vec) (b i) :
    aim (x+y) b i = aim x b i + aim y b i := by standardize; rw [Matrix.mulVec_add]; rfl

private theorem aim_sub (x y : Vec) (b i) :
    aim (x-y) b i = aim x b i - aim y b i := by standardize; rw [Matrix.mulVec_sub]; rfl

variable [z.PitchEngine]
include a

theorem ax_scale (hx : g.Mod (hvnorm x)) {c : ℝˢ} (hc : g.Mod c) :
    (z.rowAx r t (c • x) X).val =ₐ[g.v] c^2 * (z.rowAx r t x X).val := by
  refine (a.costs_ax (by trop)).eq ((a.costs_ax hx).scale _) fun b i j => ?_
  simp only [aim_smul]; trop +ring only

theorem ax_para (hx : g.Mod (hvnorm x)) (hy : g.Mod (hvnorm y)) :
    (z.rowAx r t (x+y) X).val + (z.rowAx r t (x-y) X).val =ₐ[g.v]
      2 * (z.rowAx r t x X).val + 2 * (z.rowAx r t y X).val := by
  refine ((a.costs_ax (by trop)).add (a.costs_ax (by trop))).eq
    (((a.costs_ax hx).scale _).add ((a.costs_ax hy).scale _)) fun b i j => ?_
  simp only [aim_add, aim_sub]; trop +ring only

/-- A Euclidean motions criterion. -/
theorem trace_orthogonal (A : HGL Col ℝ) (n : g.Mod (hfrob (hm A)))
    (orth : htrans (hm A) * hm A = (1 : Gram)) :
    (Scale.sum (fun i => z.rowAx r t (Freeze.swing A (hsingle i 1)) X)).val =ₐ[g.v]
      m * (z.rowSum r t X).val := by
  refine (a.costs_columns (C:=fun b => htrans (hm (brace b)) * htrans (hm A))
    ?_).eq a.costs_trace ?_
  · intro k
    refine (a.costs_ax (by unfold Freeze.swing; trop)).atMatrix fun b i j => ?_
    have e (i) : aim (Freeze.swing A (hsingle k 1)) b i =
        (htrans (hm (brace b)) * htrans (hm A) : Gram) i k := by
      standardize; rw [Matrix.mulVec_mulVec]; simp
    rw [e,e]; trop
  · intro b i j
    rw [show htrans (hm (brace b)) * htrans (hm A) *
        htrans (htrans (hm (brace b)) * htrans (hm A)) = covary b by
      standardize with orth
      simp only [Matrix.transpose_mul,Matrix.transpose_transpose]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.transpose A.val),orth,
        Matrix.one_mul]]
    trop

theorem sum_motion {s : Move} {A : HGL Col ℝ} (u : Realizes s A) (n : g.Mod (hfrob (hm A)))
    (orth : htrans (hm A) * hm A = (1 : Gram)) :
    (z.rowSum r t (z.motion s X)).val =ₐ[g.v] (z.rowSum r t X).val := by
  have : Scale.sum (fun i => z.rowAx r t (hsingle i 1) (z.motion s X)) =ₐ[g.v]
      Scale.sum (fun i => z.rowAx r t (Freeze.swing A (hsingle i 1)) X) := by
    have := a.zone.small
    vfocus_sum; intro i; exact a.ax_motion u n (by trop)
  xtrop only [this,(a.carry u n).trace, a.trace_orthogonal A n orth,a.zone]

end Recital

end Archive
end OAI.NumberTheory.RankCircuits
