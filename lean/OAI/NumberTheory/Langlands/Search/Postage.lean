module

public import OAI.NumberTheory.Langlands.Search.Receipt.ReceiptMix
public import OAI.NumberTheory.Langlands.EN.World.Optimizer
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.EN.WorldCost
import OAI.NumberTheory.Langlands.SunJ

/-!
# From a printed world to a basic compartment

This and the companion file for local compartments package a bridge used
across the P1 and P7 developments. An emitter on a world W is the source;
the target is based on an arithmetic/measurement-stage LMS. At positive
time t (squared-scale parameter), we have a map at all sites (here just
for one labelled object of the emitter). See `Postage` for the requirements.

* At time chosen according to the desired search parameter Λ (and total
  source rank), we get a compartment involving the two score spaces.
* Essential is compatibility of optimizers on the *ambient* spaces,
  not just metric/reward compatibility. In fact we show slope compatibility
  for general lists of references from the emitter, as well as general
  square-integrable tilt scores.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Search

open EN Arrows LMS

variable {K : LabelKit} {V : Type} {C : Ac.{0}} [Tensor C] [Rows C]

structure Postage (W : World K V) (B : ALab K) (D : ArithSetup C V) (A : Row C) (t : ℝ)
    (g : ∀ q, State (W.geo q) B.lab → D.system q A) : Prop where
  wt : D.wt = W.wt
  zero : g .gen 0 = 0
  solar (v x) : g (.loc v) (W.sun v x) = D.sun v (g .gen x)
  height (x) : D.height (g .gen x) = ↑t * W.height x
  optimizer {s : RefSpec V} : s.Valid W.wt → ∀ z,
    g .gen (W.minimizer s z) = D.minimizer s (fun i => g _ (z i))
  mix (k) : DyadicMix t (g .gen) k

  closed_dist (v) {x y} : x ∈ Em.closedEm (W.loc v) B → y ∈ Em.closedEm (W.loc v) B →
    dist (g (.loc v) x) (g (.loc v) y) ^ 2 = t * dist x y ^ 2

/-- API leaf (`ScoreDegree`). -/
class PairHead : Prop where
  eq_pair {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (F : Score2 L) (u : L) :
    F.degree u = ↑(pairing (.ind u) F)

namespace Postage

open Combinatorics.Langlands Geometry.Langlands

variable {S : Type} [CompleteLattice S] [Ranked S] [CutOK S]

section Map
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {U : Type}
  (d : Score2 L → U) (j : U → Score2 S)

def map (F : Score L) : Score S :=
  (j (d (Receipt.ltwo F))).toScore

omit [CutOK S] in
theorem map_val (F : Score2 L) : map d j F = (j (d F)).toScore := by
  rw [map, Receipt.ltwo_toScore]
end Map

variable [EmSceneTheorem] [RecognitionAPI.{0}] [EmJointTheorem] [FlagLayerTheorem.{0}]
variable {W : World K V} [GoodWorld W] {P : ALab.Plan K} {hr : RatesOK W.gen P.N}
variable (i : (emScene W.gen P hr).Indicators)
variable {X : P.rows.Obj} {D : ArithSetup C V} {A : Row C} {E : Degree S} {f : D.G A → Score2 S}
variable {t : ℝ} {g : ∀ q, State (W.geo q) (P.label X).lab → D.system q A}
  (p : Postage W (P.label X) D A t g) (r : Receipt D E f)


include p r in
theorem hn {s : RefSpec V} (hs : s.Valid W.wt) {z} (hz : W.ClosedRefs s (P.label X) z)
    {e : FlagDegree S} (he : ∀ x, e (f x) = -D.cost s (fun j => g _ (z j)) x) :
    map i.genState (f ∘ g .gen) (W.costFlag i hs hz).degree.hn = e.degree.hn := by
  conv_lhs =>
    rw [← Degree.hn2_eq _ (FlagLayerTheorem.degree_hn_l2 _)]
  rw [map_val, Function.comp_apply, ← W.minimizer_eq i hs hz, p.optimizer hs,
    r.minimizer (p.wt.symm ▸ hs) _ he, e.degree.hn2_eq (FlagLayerTheorem.degree_hn_l2 e)]

variable [PairHead]

omit [EmSceneTheorem] [RecognitionAPI] [EmJointTheorem] in
private theorem degree_add (a b : FlagDegree S) (F : Score2 S)
    (h : ∀ x, b x = a x + ↑(pairing x F)) :
    b.degree = a.degree + F.degree := by
  ext u
  rw [FlagLayerTheorem.degree_val, Degree.add_apply, FlagLayerTheorem.degree_val,
    PairHead.eq_pair, h]

include p r

theorem tilted_hn {s : RefSpec V} (hs : s.Valid W.wt) {z} (hz : W.ClosedRefs s (P.label X) z)
    {e : FlagDegree S} (he : ∀ x, e (f x) = -D.cost s (fun j => g _ (z j)) x)
    (F : Score2 (Sb (i.gen X))) :
    let H := map (i.genState (X := X)) (f ∘ g .gen)
    H ((W.costFlag i hs hz).degree + F.degree).hn = (e.degree + (H F).degree).hn := by
  let s' := s.append (.oneGen V)
  have hs' : s'.Valid W.wt := hs.append_generic (fun _ => zero_le_one)
  let u := i.genState F
  let z' := W.append s (.oneGen V) z (fun _ => u)
  have hz' : W.ClosedRefs s' (P.label X) z' := by
    rintro (j|_)
    · exact hz j
    · exact i.chart.mem F
  have source : (W.costFlag i hs' hz').degree = (W.costFlag i hs hz).degree + F.degree := by
    apply degree_add
    intro x
    rw [W.costFlag_apply, W.costFlag_apply, W.cost_tilt, ← i.chart.pairing]
    exact EReal.neg_sub (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  obtain ⟨e', he'⟩ := r.flag (p.wt.symm ▸ hs') (fun j => g _ (z' j))
  dsimp only
  rw [← source, p.hn i r hs' hz' he', map_val]
  congr 1
  apply degree_add
  rintro x
  obtain ⟨x,rfl⟩ := r.surj x
  let := r.cone
  have append : (fun j => g _ (z' j)) =
      appendRefs (Y := fun q => D.system q A) s (.oneGen V)
        (fun j => g _ (z j)) (fun _ => g .gen u) := by
    funext j
    cases j <;> rfl
  have gen : (D.sunMap A .gen).J x (g .gen u) = pairing x (g .gen u) :=
    SunMap.J_id ..
  rw [he', he, Function.comp_apply, Score2.pairing_eq, r.pair, append]
  unfold ArithSetup.cost
  erw [augCost_append, ← (lossSum_oneGen (D.sunMap A) (g .gen u) x).trans gen]
  exact EReal.neg_sub (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

theorem basic {Λ : ℝ} (hΛ : 0 < Λ) (hm : 0 < den (Sb (i.gen X)))
    (ht : t = (den (Sb (i.gen X)) * Λ ^ 2)⁻¹) :
    BasicCompartment Λ (W.flagDegree i X).degree E (map i.genState (f ∘ g .gen)) := by
  let H := map (i.genState (X := X)) (f ∘ g .gen)
  have tuple (k : ℕ) : ExtendsLift Λ H (2^k) :=
    r.extends_of_mix hΛ hm _ i.chart.isometry i.chart.zero _ p.zero (ht ▸ p.mix k)
  refine ⟨Receipt.lift_of_extends (tuple 0), ?_, r.neutral, tuple, ?_, ?_⟩
  · constructor
    · intro x
      rw [FlagLayerTheorem.degree_val, W.flagDegree_apply]
      rw [EReal.neg_le_zero]
      exact WorldLaw.height_nonneg _
    · rw [FlagLayerTheorem.degree_val, W.flagDegree_apply, i.genState_ind, i.lens.read_top]
      change -W.height (warm (0 : State W.gen (P.label X).lab) 1) = _
      rw [WorldLaw.height_warm, WorldLaw.height_zero, neg_zero]
  · intro F hF
    let x : Score2 (Sb (i.gen X)) := ⟨F,hF.l2⟩
    rw [show F = x.toScore from rfl]
    rw [map_val, Function.comp_apply, r.lovasz, W.lovasz_flagDegree, p.height,
      mul_neg, ← mul_assoc, ← EReal.coe_mul, ht,
      mul_inv_cancel₀ (mul_pos hm (pow_pos hΛ _)).ne', EReal.coe_one, one_mul]
  · intro F hF
    let s := RefSpec.base W.wt ∅
    have hs : s.Valid W.wt := RefSpec.valid_base WorldLaw.wt_nonneg ∅
    let z : W.Refs s (P.label X).lab := fun _ => 0
    have hz : W.ClosedRefs s (P.label X) z :=
      fun j => (Finset.notMem_empty _ j.property).elim
    obtain ⟨e, he⟩ := r.flag (p.wt.symm ▸ hs) (fun j => g _ (z j))
    have hdeg : e.degree = E := by
      have eq : (fun j => g _ (z j)) = fun _ => 0 :=
        funext fun j => (Finset.notMem_empty _ j.property).elim
      refine r.degree_eq (fun x => ?_)
      rw [he, eq, ArithSetup.cost, augCost_zero]
    rw [← hdeg]
    exact p.tilted_hn i r hs hz he ⟨F,hF.l2⟩

end Postage
end OAI.NumberTheory.Langlands.Search
