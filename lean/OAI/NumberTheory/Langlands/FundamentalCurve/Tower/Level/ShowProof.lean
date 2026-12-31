module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Show
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Air.Good.Sew
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Stock
import OAI.NumberTheory.Langlands.ED.Width.WidthBlockBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spray
public import OAI.NumberTheory.Langlands.SpinCost
import OAI.NumberTheory.Langlands.ED.Upper.UpperPath

/-!
# Scene assembly proof
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
open Pairing ED Forms
variable [Division] [Algebra K0 B.k] [L.BenchKit] [L.Running]
open scoped BenchKit
variable {X Y : L.Spool} {d : Type} [Fintype d]
variable [Points B.k] [Points.FramesAPI B.k]
variable {H : Harmonic L.ground.K} {m : Metering (L.groundKit H)}
variable {S : Set L.Z} {F U : Pattern L.Z} {c : L.Z → ℝ}
variable {p q : L.CompactPt → ℝ} {f : L.Z} {δ : ℝ}
variable {D : Set (Width d)} {s : Scene d X}
variable {e ι : Type} [Fintype e] [Fintype ι] {G : Diagram e L.H.B}
open scoped PTensor

omit [Division] in
lemma Slate.leads {d : Type} [Fintype d] {D : Set (Width d)} (h : Upper D)
    {W V} (hw : W ∈ D) (k : Width.Nonneg (V-W)) : Slate.Leads D W V :=
  h.path_induction hw k _ (fun _ hw x _ hx p => p.trans (.step x hw hx)) (.refl _)

namespace Scene.Play

lemma assemble (h : s.Play D S F U c p q δ) {Y : L.Spool} {r : Scene (d ⊕ e) Y}
    (hr : r.Good (joint D Set.univ)) (hy : Y.h.rank = X.h.rank)
    (k : ∀ V ∈ D, ∀ T, Hand (s.page V) (r.page (V.sum T)))
    {W : Width (d ⊕ e)} (hw : W.corner Sum.inl = 0)
    (ha : r.Audit W S c δ)
    {a} (hs : shapeWidth a = W)
    {z zf} (h₁ : Aimed m r.air.tube a z δ) (h₂ : Aimed m (freeze r.air.tube f) a zf δ)
    (hc : Y.Course (fun x => r.air.tube.lat x 0) p q δ) :
    Commission m S F U p q f z zf δ := by
  have hm := h.good.upper.joint_right_univ.mpr (hw ▸ h.zero : W.corner Sum.inl ∈ D)
  obtain ⟨Ω,hi,lo⟩ := h.sandwich
  refine ⟨_,_,_,r.slate,_,_,_,hr.slate, hs,h₁,h₂,hc,Ω,?_,?_⟩
  · obtain ⟨V,v,j,t⟩ := hi
    obtain ⟨T,_,w⟩ := Upper.univ.larger_left (X := W) (W := V) (by rwa [hw,sub_zero])
    exact ⟨_,_,Slate.leads hr.upper hm w,(k V v T).peak t,hr.budget hm ha⟩
  · intro R hR
    obtain ⟨V,v,j,t⟩ := lo R (hy ▸ hR)
    obtain ⟨T,_,w⟩ := Upper.univ.larger_left (X := -W) (W := -V)
      (by simpa [hw] using j)
    refine ⟨V.sum (-T),Slate.leads hr.upper (sum_mem_joint v trivial) ?_,(k _ v _).pit t⟩
    have ht : -(V.sum (-T)) = (-V).sum T := by ext (i|i) (j|j) : 2 <;> simp
    rw [sub_eq_add_neg, ht, add_comm]
    rwa [sub_neg_eq_add] at w

end Scene.Play

omit [SecondCountableTopology T.K] [Division] [Algebra K0 B.k] [L.BenchKit] [L.Running]
  [Points B.k] [Points.FramesAPI B.k] in
public lemma Spool.rank_tensor (X Y : L.Spool) :
    (X.tensor Y).h.rank = X.h.rank * Y.h.rank := L.H.rank_tensor ..

variable [L.Stock] [L.Outlook] [B.R.Spot] [L.WindowDepth]
variable [Division.Laws] [PencilExtension.{0}] [HaveDiffuse] [Framed.ProductLaw]

public theorem shows (τ : L.transverse.Tariff)
    (hr : ∀ a, L.H.kEnd (L.scalarHom (algebraMap K0 B.k a)) = L.hScalar a) :
    Shows m := by
  rintro S F U p q f t δ ⟨d,e,ι,_,_,_,u,v,x,y,X,s,D,c,G,P,h,hG,k,E,J,hE,hJ,clean⟩
  obtain ⟨z,hz,diff,hd⟩ := Stock.diffuse_spect (L := L)
  let Z := Spool.hard L z
  change Z.h.rank = 1 at hz
  have hP : P.spool.h.rank = 1 := (L.H.rank_iso (P.g.e 0)).symm.trans hG
  have hy : (P.spool.tensor Z).h.rank = 1 := by rw [Spool.rank_tensor,hP,hz,mul_one]
  have hn : (X.tensor (P.spool.tensor Z)).h.rank = X.h.rank := by
    rw [Spool.rank_tensor,hy,mul_one]
  obtain ⟨A,hA,g,a,b,w⟩ := h.good.air.sew hr P
    (show Z.Pos from lt_of_lt_of_eq zero_lt_one hz.symm) hd
  obtain ⟨_,_,k₁,k₂,r,fee⟩ := k Z hz
  obtain ⟨_,_,hs,hand⟩ := h.good.setting Outlook.valid hA hy g k₁ k₂
  obtain ⟨aim,aimf⟩ := sprayWeave clean h.good.air.pos P.spool_pos w hE hJ
  refine h.assemble hs hn hand (by simp [mixedWidth]) ?_ (shapeWidth_motif x y) aim aimf ?_
  · exact ⟨by rw [hn]; exact r, fun z hz => by rw [hn]; exact fee z hz _ (g.box hA z)⟩
  · change Spool.Course _ (fun z => A.tube.lat z 0) _ _ _
    simp_rw [← Width.sum_zero_zero, w.lat]
    exact h.course.wr τ (Y := P.spool.tensor Z)
      (G := (P.still.tube.lat 1 0).tensor Z.h.form)
      ((P.still_bounded τ 0).tensor τ (Spool.boundedLat_const (.refl τ)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
