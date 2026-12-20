/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Shelf
public import OAI.NumberTheory.RankCircuits.Por.Uniform

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Por Arena

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V : C.Obj} {W : D.Obj}
variable {f : CutMap V W} (h : Proportional f)

namespace Defect
include h

lemma self (X : V.Flag) :
    (f.map X).nnorm^2 = X.nnorm^2 := by
  obtain ⟨k,t⟩ := h.scale
  rw [← Flag.npair_self, ← Flag.npair_self,Flag.npair_eq,Flag.npair_eq,t.pair_self]
  field_simp [V.volumeUnit_pos.ne',W.volumeUnit_pos.ne']
  rw [h.src,h.tgt,t.total]; ring

lemma cross (X Y : V.Flag) :
    X.npair Y ≤ (f.map X).npair (f.map Y) := by
  obtain ⟨k,t⟩ := h.scale
  rw [Flag.npair_eq,Flag.npair_eq]
  apply (div_le_div_iff₀ V.volumeUnit_pos W.volumeUnit_pos).mpr
  exact le_trans (by rw [h.src,h.tgt,t.total]; ring_nf; exact le_refl _)
    (mul_le_mul_of_nonneg_right (t.pair X Y) V.volumeUnit_pos.le)


lemma defect (X Y : V.Flag) :
    (f.map (X+Y)).nd (f.map X + f.map Y) ^ 2 ≤
      2*((f.map X).npair (f.map Y) - X.npair Y) := by
  have z := ((f.map (X+Y)).unitPt).pair_superadd_right
    (f.map X).unitPt (f.map Y).unitPt
  have k := le_trans (add_le_add (cross h (X+Y) X) (cross h (X+Y) Y)) z
  rw [Flag.nd,Flag.unitPt_add,Pt.d_sq,self h,Pt.norm_add_sq,self h,self h]
  unfold Flag.nnorm Flag.npair at *
  rw [Flag.unitPt_add X Y] at *
  rw [Pt.norm_add_sq]
  have e : (X.unitPt+Y.unitPt).pair X.unitPt + (X.unitPt+Y.unitPt).pair Y.unitPt =
      X.unitPt.norm^2 + Y.unitPt.norm^2 + 2*X.unitPt.pair Y.unitPt := by
    flat X.unitPt Y.unitPt
    ring
  rw [e] at k
  linear_combination 2*k

end Defect

/-- Add a limited real multiple of a flag. -/
def adjoin (X : V.Flag) (t : ℝ) (P : V.Flag) : V.Flag :=
  X + P.scale (std t) (by trop)

@[legal] lemma legal_adjoin (t : ℝ) :
    Legal (fun (X : V.Flag) (P : V.Flag) => adjoin X t P) := by unfold adjoin; legal

lemma adjoin_unit (X : V.Flag) (t : ℝ) (P : V.Flag) :
    (adjoin X t P).unitPt = X.unitPt + G.ofReal t • P.unitPt := by
  rw [adjoin,Flag.unitPt_add,Flag.unitPt_scale,Scale.res_std]



lemma adjoin_near (X Y : V.Flag) (t : ℝ) (P Q : V.Flag)
    (e : X.nd Y ≺ 1) (g : P.nd Q ≺ 1) : (adjoin X t P).nd (adjoin Y t Q) ≺ 1 := by
  rw [Flag.nd,adjoin_unit,adjoin_unit]
  have k := X.unitPt.d_add Y.unitPt (G.ofReal t • P.unitPt) (G.ofReal t • Q.unitPt)
  rw [Pt.d_smul] at k
  have m : G.ofReal t ≼ 1 := by rtrop
  trop

namespace Slope

open Stairs

variable (S : Slope V) (R : Slope W)
include h

private lemma add_law (X P : V.Flag) (t : ℝ)
    (b : P.npair X - (f.map P).npair (f.map X) ≺ 1) :
    (f.map (adjoin X t P)).nd (adjoin (f.map X) t (f.map P)) ≺ 1 := by
  have m : G.Mod (std t) := by trop
  have k := Defect.defect h X (P.scale _ m)
  rw [CutMap.map_scale] at k
  simp only [Flag.npair,Flag.unitPt_scale,Pt.pair_smul,Scale.res_std, ← mul_sub] at k
  rw [Flag.npair_comm P, Flag.npair_comm (f.map P)] at b
  unfold adjoin
  have l : G.ofReal t ≼ 1 := by rtrop
  trop only [b,k,l]


lemma adjoin_lift
    (lift : ∀ r, StairFrac r → f (S.tail r) = R.tail r)
    (X : V.Flag)
    (sig : ∀ i, 1 ≼ frac i → S.signal X i - R.signal (f.map X) i ≺ 1)
    (t : ℝ) :
    (f.map (adjoin X t S.flag)).nd (adjoin (f.map X) t R.flag) ≺ 1 := by
  obtain ⟨u,p,q,b⟩ := S.compare R X (f.map X) (by rw [h.ntr]; trop) sig
  rw [← S.shelf_lift u R lift] at b
  have k := add_law h X _ t b
  rw [S.shelf_lift u R lift] at k
  let A := adjoin X t S.flag
  let B := adjoin X t (S.shelf u)
  let Y := f.map X
  let C := adjoin Y t (R.shelf u)
  let D := adjoin Y t R.flag
  change (f.map A).nd D ≺ 1
  change (f.map B).nd C ≺ 1 at k
  have l : A.nd B ≺ 1 := by
    rw [Flag.nd_comm]
    exact adjoin_near X X _ _ _ (by rw [Flag.nd_self]; trop) (S.shelf_small _ p q)
  have r : C.nd D ≺ 1 :=
    adjoin_near Y Y _ _ _ (by rw [Flag.nd_self]; trop) (R.shelf_small _ p q)
  trop only [k,l,r,h.nd A B, (f.map A).nd_triangle (f.map B) D,
    (f.map B).nd_triangle C D]

end Slope
end OAI.NumberTheory.RankCircuits.Collision
