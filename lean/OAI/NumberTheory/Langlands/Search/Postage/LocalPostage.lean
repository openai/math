module

public import OAI.NumberTheory.Langlands.Search.LocalCompartmentPlus.LocalPlus
public import OAI.NumberTheory.Langlands.Search.Postage
public import OAI.NumberTheory.Langlands.EN.World.AtlasPack
import OAI.NumberTheory.Langlands.EN.WorldCost
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Local compartments from postage

Here the emitter source degree is written in terms of FlagDegree;
it can be identified with the Atlas degree by `EN.World.degree_eq`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Postage

open Combinatorics.Langlands Geometry.Langlands

open EN LMS Arrows

variable {K : LabelKit} {V : Type} {C : Ac.{0}} [Tensor C] [Rows C]

private def spec (v : V) (n : ℝ) : RefSpec V where
  ι := Unit
  site _ := .loc v
  w _ := n

set_option backward.isDefEq.respectTransparency.types false in
private theorem valid {wt : V → ℝ} (hw : ∀ v, 0 ≤ wt v) (v) :
    (spec v (wt v)).Valid wt := by
  classical
  refine ⟨fun _ => hw v, ?_⟩
  intro v'
  let s := spec v (wt v)
  by_cases h : v = v'
  · subst v'
    calc
      _ ≤ ∑ j, s.w j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hw v)
      _ = wt v := by simp [s, spec]
  · have hempty : s.fiber (.loc v') = ∅ := Finset.eq_empty_of_forall_notMem fun _ hj =>
      h (RefSite.loc.inj (RefSpec.mem_fiber.mp hj))
    rw [hempty, Finset.sum_empty]
    exact hw v'

private theorem neg_aug
    {X : Type} [MetricSpace X] [Zero X] (height : X → EReal)
    {Y : RefSite V → Type} [∀ p, MetricSpace (Y p)] [∀ p, Zero (Y p)]
    (R : ∀ p, SunMap X (Y p)) (v : V) (n) (y : Y (.loc v)) (x) :
    -augCost height R (spec v n) (fun _ => y) x =
      -height x + ↑(n * (R (.loc v)).J x y) := by

  have : lossSum R (spec v n) (fun _ => y) x = n * (R (.loc v)).J x y := by
    change (∑ _ : Unit, n * (R (.loc v)).J x y) = _
    simp
  erw [augCost, this]
  exact EReal.neg_sub (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

variable [AtlasTheorem] [AtlasPrismTheorem] [PairHead]

variable {S : Type} [CompleteLattice S] [Ranked S] [CutOK S]
variable [EmAtlasTheorem] [RecognitionAPI.{0}] [EmJointTheorem] [FlagLayerTheorem.{0}]
variable {W : World K V} [GoodWorld W] {P : ALab.Plan K} {hr : RatesOK W.gen P.N}
variable {i : (emScene W.gen P hr).Indicators}
variable {X : P.rows.Obj} {D : ArithSetup C V} {A : Row C} {E : Degree S} {f : D.G A → Score2 S}
variable {t : ℝ} {g : ∀ q, State (W.geo q) (P.label X).lab → D.system q A}
  (p : Postage W (P.label X) D A t g) (r : Receipt D E f)

variable {hp : ∀ v, 0 < W.wt v}
variable {w : ∀ v, (emScene (W.loc v) P (hr.solar (W.sun v))).Windows}
variable {v : V}
variable (Q : ((W.atlas P hr hp).present i w).Room ((W.atlas P hr hp).station i w) v X)
variable {Y : Type} [Lattice Y] [Ranked Y] [BT Y] {o : Y}
  {P' : Prism S o} {b : D.L v A → Y} (wr : WindowReceipt D f v P' b)

include p r wr

private theorem adj (x : Q) :
    let H := map (i.genState (X := X)) (f ∘ g .gen)
    ∃ d e, Q.prism.Adjusts (W.flagDegree i X).degree (W.wt v) x d ∧
      P'.Adjusts E (W.wt v) (b (g (.loc v) ((w v).localState Q x))) e ∧
      H d.hn = e.hn ∧ ∀ F : Score2 (Sb (i.gen X)),
        H (d + F.degree).hn = (e + (H F).degree).hn := by
  let s := spec v (W.wt v)
  let y := (w v).localState Q x
  let z : W.Refs s (P.label X).lab := fun _ => y
  have hs : s.Valid W.wt := valid WorldLaw.wt_nonneg v
  have hz : W.ClosedRefs s (P.label X) z := fun _ => ((w v).chart Q).mem x
  obtain ⟨e, he⟩ := r.flag (p.wt.symm ▸ hs) (fun j => g _ (z j))
  refine ⟨(W.costFlag i hs hz).degree, e.degree, ?_, ?_, p.hn i r hs hz he,
    p.tilted_hn i r hs hz he⟩
  · intro u
    rw [FlagLayerTheorem.degree_val, FlagLayerTheorem.degree_val,
      W.costFlag_apply, W.flagDegree_apply]
    have hj := W.decode_j Q (.ind u) x
    change _ = (_ : EReal) + ↑(W.wt v * Q.prism.J (Score2.ind u) x)
    rw [hj]
    exact neg_aug _ (W.sunFamily _) v (W.wt v) y _
  · intro u
    obtain ⟨m, hm⟩ := r.surj (.ind u)
    rw [FlagLayerTheorem.degree_val, ← hm, he, r.head u m hm]
    change _ = (_ : EReal) + ↑(W.wt v * P'.J (Score2.ind u) (b (g (.loc v) y)))
    rw [← hm, wr.J]
    exact neg_aug _ (D.sunMap _) v (W.wt v) (g (.loc v) y) _

theorem plus {Λ : ℝ} (hΛ : 0 < Λ) (hm : 0 < den (Sb (i.gen X)))
    (ht : t = (den (Sb (i.gen X)) * Λ ^ 2)⁻¹) :
    LocalCompartmentPlus Λ (W.flagDegree i X).degree E (map i.genState (f ∘ g .gen))
      (W.wt v) Q.prism P' (b ∘ g (.loc v) ∘ (w v).localState Q) where
  toBasicCompartment := p.basic i r hΛ hm ht
  dist {x y} _ _ := by
    simp only [Function.comp_apply, wr.dist_eq]
    rw [← BTMetric.dist_eq_d₂ x y]
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    have c := (w v).chart Q
    rw [p.closed_dist v (c.mem x) (c.mem y), c.dist, ht, div_pow, mul_pow, Real.sq_sqrt hm.le,
      div_eq_mul_inv, mul_comm]
  send {F} hF := by
    let x : Score2 (Sb (i.gen X)) := ⟨F,hF.l2⟩
    rw [show F = x.toScore from rfl]
    simp only [Function.comp_apply, W.decode_send, p.solar, map_val, wr.send]
  local_hn {x} _ := by
    obtain ⟨d,e,hd,he,h,_⟩ := p.adj r Q wr x
    exact ⟨d,e,hd,he,h⟩
  joint_hn {x} _ := by
    obtain ⟨d,e,hd,he,_,h⟩ := p.adj r Q wr x
    exact ⟨d,e,hd,he,fun F hF => h ⟨F,hF.l2⟩⟩

end OAI.NumberTheory.Langlands.Search.Postage
