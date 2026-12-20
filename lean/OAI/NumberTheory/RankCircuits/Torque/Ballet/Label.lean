/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Moment
public import OAI.NumberTheory.RankCircuits.Torque.Sticky.Machine

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj} {a : w.Bundle V V'}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}
variable {p : Play d q ε V} {z : G.R} {m K : ℝ}


open Velo Arena

section
variable (d q)

/-- Meaning of label in one lane. Velocity variable seen by
the label is σ v. Subtract relative beat field to return to
coordinates centered at base. -/
def content (j : ℕ) (f : Sticky.Label) (i : Bin) (l : lane) : Velo.Label :=
  fun v => q.δ d * (f i (σ d q l * v.1) (air d q l) -
    (riff j i + d.η * air d q l) * (σ d q l * v.1))

end

namespace Fit
variable (hp : Fit p z K)

/-- Packed witness for the bin. -/
def Labelled (j : ℕ) (a : ℝ) (f : Sticky.Label) (i : Bin) (X : V.Flag) : Prop :=
  ∃ L, Shows p z X L ∧ ∀ l, hp.Read a (content d q j f i l) (L l)

namespace Labelled
variable {hp} {j : ℕ} {a b : ℝ} {f g : Sticky.Label} {i : Bin} {X Y : V.Flag}
variable (x : hp.Labelled j a f i X)
include x

lemma ui : X.unitPt.UI p.y.base.unitPt :=
  let ⟨_,showX,h⟩ := x
  showX.ui (hp.base p.live_y) (fun l => (h l).ui)

lemma inf (y : hp.Labelled j a g i Y) :
    hp.Labelled j a (f⊓g) i (X⊓Y) := by
  obtain ⟨_,sx,h⟩ := x; obtain ⟨_,sy,k⟩ := y
  refine ⟨_,sx.inf sy,fun l => ((h l).inf (k l)).congr fun v => ?_⟩
  simp only [content,Pi.inf_apply]

  rw [inf_sub, mul_min_of_nonneg _ _ (q.δ_pos d).le]

lemma sup (y : hp.Labelled j a g i Y) :
    hp.Labelled j a (f⊔g) i (X⊔Y) := by
  obtain ⟨_,sx,h⟩ := x; obtain ⟨_,sy,k⟩ := y
  refine ⟨_,sx.sup sy,fun l => ((h l).sup (k l)).congr fun v => ?_⟩
  simp only [content,Pi.sup_apply]
  rw [sup_sub, mul_max_of_nonneg _ _ (q.δ_pos d).le]

lemma mid (y : hp.Labelled j a g i Y) :
    hp.Labelled j a (halfSum f g) i (X.seg Y (std (1/2:ℝ))) := by
  obtain ⟨_,sx,h⟩ := x; obtain ⟨_,sy,k⟩ := y
  refine ⟨_,sx.seg sy _,fun l => ((h l).seg (k l) half).congr fun v => ?_⟩
  unfold content halfSum; ring

lemma order (y : hp.Labelled j b g i Y)
    (le : ∀ v w, |w| ≤ 1 → f i v w + |b-a| ≤ g i v w) :
    X.ntail Y 0 ≺ 1 := by
  obtain ⟨_,sx,h⟩ := x; obtain ⟨_,sy,k⟩ := y
  have o := (sx.tail_sq sy 0 (by trop)).tiny fun l => by
    have z := (h l).order (k l) fun v => by
      unfold content
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by
        linarith [le (σ d q l * v.1) _ (air_abs d q l)]) (q.δ_pos d).le
    trop only [z]
  trop only [o]


lemma trace (y : hp.Labelled j a g i Y) {X' Y' f' g'}
    (x' : hp.Labelled j b f' i X') (y' : hp.Labelled j b g' i Y')
    (eq : f-g=f'-g') :
    X.ntr-Y.ntr =ₐ[2] X'.ntr-Y'.ntr := by
  obtain ⟨_,sx,h⟩ := x; obtain ⟨_,sy,k⟩ := y
  obtain ⟨_,sx',h'⟩ := x'; obtain ⟨_,sy',k'⟩ := y'
  refine (sx.tr.sub sy.tr).cmp (sx'.tr.sub sy'.tr) fun l => ?_
  apply (((h l).trace (k l)).eq ((h' l).trace (k' l))).mp
  congr 2
  funext v
  have e := congrFun (congrFun (congrFun eq i) (σ d q l * v.1)) (air d q l)
  simp only [Pi.sub_apply] at e
  unfold content
  linear_combination q.δ d * e

end Labelled

lemma accuracy {e : ℝ} (ep : 0 < e) :
    ∃ c > 0, ∀ {j a f g i X Y},
      hp.Labelled j a f i X → hp.Labelled j a g i Y →
      (∀ v w, |w| ≤ 1 → |f i v w - g i v w| ≤ c*(1+v^2)) →
      Span X Y e := by
  obtain ⟨c,pos,h⟩ := hp.control ep
  refine ⟨c,pos,?_⟩
  rintro j a f g i X Y ⟨_,sx,x⟩ ⟨_,sy,y⟩ le
  refine sx.span sy fun l => h (x l) (y l) (fun v => ?_)

  have t := le (σ d q l * v.1) _ (air_abs d q l)
  rw [mul_pow,(σ_sign d q l).square,one_mul] at t
  unfold content
  rw [← mul_sub,abs_mul,abs_of_pos (q.δ_pos d),sub_sub_sub_cancel_right]
  exact mul_le_mul_of_nonneg_left t (q.δ_pos d).le

/-- Strands. -/
lemma strand (j k) (A : Card) {a} (nn : 0 ≤ a) (i) :
    hp.Labelled j a (A.stripe k) i (p.pose j k p.y A a i) := by
  refine ⟨_, hp.pose p.live_y _ _ _ _ _, fun l => ?_⟩
  refine ((hp.draw_line (timing_st d q j k i l)).shift (mix_st d q _ _ l)).congr
    (fun v => ?_) |>.read nn
  unfold content Card.stripe
  ring

end Fit
