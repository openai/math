module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Spin
public import OAI.NumberTheory.RankCircuits.Harp.Beat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z : Archive) [z.Ukulele] [z.PitchEngine] [z.Printer] [z.Weld]

open scoped Square.CastFees
local notation "ρ" => topS.res

open Harp Sync MatTrop

variable {z} {r : Row} {t τ : ℝˢ} {x y : Vec} {F P X Y : z.Z.Pt}
local notation "g" => gS.v
local notation "ℰ" => z.harp.pitchAt r t
local notation "J" => z.harp.rateAt r t

open Igneous.Freeze (swing)

variable (z) in
/-- Availability of plane rotations fixing the output F through g. -/
structure Wheel (F : z.Z.Pt) (x y : Vec) : Prop where
  left : gS.Mod (hvnorm x)
  right : gS.Mod (hvnorm y)
  step {c s : ℝˢ} : c^2 + s^2 = 1 →
    ∃ m A, Realizes m A ∧ Turn A ∧ gS.Tiny (len F (z.motion m F)) ∧
      swing A x = c • x - s • y ∧ swing A y = s • x + c • y

theorem Wheel.start (w : z.Wheel F x y) (n : z.StringOn r t F) :
    ℰ y F =ₐ[g] ℰ x F := by
  obtain ⟨m,A,u,_,d,_,e⟩ := w.step (c:=0) (s:=1) (by norm_num)
  have r₀ := n.recital
  have move := r₀.ax_motion u u.mild.1 w.right
  rw [e, show (1:ℝˢ) • x + (0:ℝˢ) • y = x by standardize; simp] at move
  exact (r₀.ax_near (r₀.carry u u.mild.1) d w.right).trans move

variable {m : Move} {A : HGL Col ℝ}

theorem StringOn.motion (n : z.StringOn r t P) (u : Realizes m A) :
    z.StringOn r t (z.motion m P) :=
  ⟨n.clean.motion _, ((z.motion m).box ..).mpr n.rail, n.recital.carry u u.mild.1⟩

theorem peg_motion (n : z.StringOn r t F) (p : z.StringOn r t P)
    (u : Realizes m A) (a : Turn A) (d : gS.Tiny (len F (z.motion m F))) :
    z.Peg r t F P (z.motion m P) where
  pos := p.motion u
  rate := (p.recital.sum_motion u u.mild.1 (turn_iff.mp a)).le
  dist := by
    rw [← dsq_aut F P (z.motion m)]
    exact dsq_close d (by rw [len_self]; trop)
      (z.len_mod_rail n.rail (p.motion u).rail)

private theorem echo
    (n : z.StringOn r t F) (p : z.StringOn r t P)
    (w : z.Wheel F x y)
    {c s j : ℝˢ} (h : c^2 + s^2 = 1) (b : gS.Mod j) :
    ∃ X, z.Peg r t F P X ∧
      ℰ x X =ₐ[g] ℰ (c • x - s • y) P ∧
      ℰ (y + j • x) X =ₐ[g] ℰ ((c-j*s) • y + (s+j*c) • x) P := by
  obtain ⟨m,A,u,a,d,r₁,r₂⟩ := w.step h
  have r₃ : swing A (y + j • x) = (c-j*s) • y + (s+j*c) • x := by
    rw [show swing A (y+j • x) = swing A y + j • swing A x by
      standardize; rw [Matrix.mulVec_add,Matrix.mulVec_smul],r₁,r₂]
    standardize; funext; simp; ring
  rw [← r₁,← r₃]
  exact ⟨_,peg_motion n p u a d,p.recital.ax_motion u u.mild.1 w.left,
    p.recital.ax_motion u u.mild.1 (by trop [w.left,w.right])⟩

private theorem pairPitch
    (p : z.StringOn r t P)
    (hx : gS.Mod (hvnorm x)) (hy : gS.Mod (hvnorm y))
    {c s : ℝˢ} (u : gS.Mod c) (v : gS.Mod s) :
    ℰ (c • x + s • y) P + ℰ (c • x - s • y) P =ₐ[g]
      2*(c^2*ℰ x P + s^2*ℰ y P) := by
  have hm : gS.Mod (hvnorm (c • x)) := by trop
  have km : gS.Mod (hvnorm (s • y)) := by trop
  rw [mul_add]
  exact (p.recital.ax_para hm km).trans (.add
    ((p.recital.ax_scale hx u).mul_left (by trop))
    ((p.recital.ax_scale hy v).mul_left (by trop)))

theorem Wheel.pair
    (w : z.Wheel F x y)
    (n : z.StringOn r t F) (p : z.StringOn r t P)
    {c s j : ℝˢ} (h : c^2 + s^2 = 1) (b : gS.Mod j) :
    ∃ X Y, z.Peg r t F P X ∧ z.Peg r t F P Y ∧
      ℰ x X + ℰ x Y =ₐ[g] 2*(c^2*ℰ x P + s^2*ℰ y P) ∧
      ℰ (y + j • x) X + ℰ (y - j • x) Y =ₐ[g]
        2*((c-j*s)^2*ℰ y P + (s+j*c)^2*ℰ x P) := by
  obtain ⟨X,d,e,f⟩ := echo n p w h b
  obtain ⟨Y,d',e',f'⟩ := echo n p w (c:=c) (s:=-s) (by rwa [neg_sq]) (j:=-j) (by trop)
  refine ⟨X,Y,d,d',?_,?_⟩
  · rw [show c • x - (-s) • y = c • x + s • y by standardize; simp] at e'
    rw [add_comm]
    exact (e'.add e).trans (pairPitch p w.left w.right (by trop) (by trop))
  · rw [show y + (-j) • x = y - j • x by standardize; simp [sub_eq_add_neg],
      neg_mul_neg,show (c-j*s) • y + (-s + -j*c) • x =
        (c-j*s) • y - (s + j*c) • x by standardize; funext; simp; ring] at f'
    exact (f.add f').trans (pairPitch p w.right w.left (by trop) (by trop))

end Archive
end OAI.NumberTheory.RankCircuits
