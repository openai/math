module

public import OAI.CategoryTheory.Langlands.SingularAPI
public import OAI.NumberTheory.Langlands.DiffLaw
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.Probability.Langlands.Call
import Mathlib.MeasureTheory.Group.Integral

/-!
# Envelope of a singular comparison

The least output enlargement (dually, greatest input shrinking)
making f cost ≤ t. Pays exactly the call; displacement to original
has law of the losses truncated from below at zero (padded).

-/

@[expose] public section

noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set
open scoped Ac

namespace SingEnv

open Probability.Langlands

local notation "S(" X ")" => Score (Sb X)

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X Y : C}
  (F : S(X)) (G : S(Y)) (f : Mor X Y) (t : ℝ)

open scoped RankMetric

attribute [local instance] RankMetric.topologicalLattice

def grow : S(Y) :=
  let A := F.addConst (-t)
  Score.ofLimits (fun x => f.push (A.ge x) ⊔ G.ge x)
    (fun _ _ h => sup_le_sup (f.push_mono (A.ge_antitone h)) (G.ge_antitone h))
    (fun x => ((f.continuous_push.tendsto _).comp (A.tendsto_ge_left x)).sup_nhds
      (G.tendsto_ge_left x))
    (by
      simpa using ((f.continuous_push.tendsto _).comp A.tendsto_ge_atBot).sup_nhds
        G.tendsto_ge_atBot)
    (by
      simpa using ((f.continuous_push.tendsto _).comp A.tendsto_ge_atTop).sup_nhds
        G.tendsto_ge_atTop)

def shrink : S(X) :=
  let B := G.addConst t
  Score.ofLimits (fun x => f.pull (B.ge x) ⊓ F.ge x)
    (fun _ _ h => inf_le_inf (f.pull_mono (B.ge_antitone h)) (F.ge_antitone h))
    (fun x => ((f.continuous_pull.tendsto _).comp (B.tendsto_ge_left x)).inf_nhds
      (F.tendsto_ge_left x))
    (by
      simpa using ((f.continuous_pull.tendsto _).comp B.tendsto_ge_atBot).inf_nhds
        F.tendsto_ge_atBot)
    (by
      simpa using ((f.continuous_pull.tendsto _).comp B.tendsto_ge_atTop).inf_nhds
        F.tendsto_ge_atTop)

lemma ge_grow (x) : (grow F G f t).ge x = f.push (F.ge (x+t)) ⊔ G.ge x := by
  change f.push ((F.addConst (-t)).ge x) ⊔ _ = _
  rw [Score.ge_addConst, sub_neg_eq_add]

lemma ge_shrink (x) : (shrink F G f t).ge x = f.pull (G.ge (x-t)) ⊓ F.ge x := by
  change f.pull ((G.addConst t).ge x) ⊓ _ = _
  rw [Score.ge_addConst]

lemma le_grow : G ≤ grow F G f t := fun _ => le_sup_right

lemma shrink_le : shrink F G f t ≤ F := fun _ => inf_le_right

lemma cost_grow : f.ScoreCost F (grow F G f t) t := by
  intro x
  rw [ge_grow, sub_add_cancel]
  exact le_sup_left

lemma cost_shrink : f.ScoreCost (shrink F G f t) G t := by
  intro x
  rw [ge_shrink, Mor.push_le_iff]
  exact inf_le_left

variable {F G f t}

lemma grow_le {A} (ha : G ≤ A) (hc : f.ScoreCost F A t) : grow F G f t ≤ A := by
  intro x
  rw [ge_grow]
  exact sup_le (by simpa using hc (x+t)) (ha x)

lemma le_shrink {A} (ha : A ≤ F) (hc : f.ScoreCost A G t) : A ≤ shrink F G f t := by
  intro x
  rw [ge_shrink]
  exact le_inf (Mor.push_le_iff.mp (hc x)) (ha x)

variable (F G f t)

lemma gap_grow (x : ℝ) {y} (hy : y ≤ x) :
    gap ((grow F G f t).ge x) (G.ge y) = gap (f.push (F.ge (x+t))) (G.ge y) := by
  rw [ge_grow, gap_eq, gap_eq, sup_assoc, sup_eq_right.mpr (G.ge_antitone hy)]

lemma gap_shrink (x : ℝ) {y} (hy : y ≤ x) :
    gap (F.ge x) ((shrink F G f t).ge y) = gap (f.push (F.ge x)) (G.ge (y-t)) := by
  rw [ge_shrink, Mor.gap_gc, gap, gap, inf_comm _ (F.ge y), ← inf_assoc,
    inf_eq_left.mpr (F.ge_antitone hy)]

variable [SingAPI C] {F G} (hF : F.L1) (hG : G.L1)

omit [SingAPI C] in
private lemma near {A : S(X)} (hF : F.L1)
    (h : Integrable (fun x => rdist (A.ge x) (F.ge x))) : A.L1 := by
  rw [Score.l1_iff_integrable_rdist] at *
  refine (h.add hF).mono' (Score.measurable_rdist_ge ..).aestronglyMeasurable
    (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (rdist_nonneg ..)]
  exact rdist_triangle ..

include hF hG

lemma l1_grow : (grow F G f t).L1 := by
  apply near hG
  refine ((singCall_integrable hF hG f t).comp_add_right t).congr (.of_forall fun x => ?_)
  dsimp only
  rw [rdist, gap_eq_zero.mpr (le_grow F G f t x), add_zero, gap_grow _ _ _ _ _ le_rfl,
    add_sub_cancel_right]

lemma l1_shrink : (shrink F G f t).L1 := by
  apply near hF
  refine (singCall_integrable hF hG f t).congr (.of_forall fun x => ?_)
  dsimp only
  rw [rdist, gap_eq_zero.mpr (shrink_le F G f t x), zero_add, gap_shrink _ _ _ _ _ le_rfl]

lemma call_grow {u : ℝ} (hu : 0 ≤ u) :
    singCall (grow F G f t) G (aid _) u = singCall F G f (t+u) := by
  rw [singCall_integral hF hG, ← integral_add_right_eq_self _ t,
    singCall_integral (l1_grow f t hF hG) hG]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [Mor.aid_push, gap_grow _ _ _ _ _ (sub_le_self x hu), ← sub_sub,
    add_sub_cancel_right]

lemma call_shrink {u : ℝ} (hu : 0 ≤ u) :
    singCall F (shrink F G f t) (aid _) u = singCall F G f (t+u) := by
  rw [singCall_integral hF hG, singCall_integral hF (l1_shrink f t hF hG)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [Mor.aid_push, gap_shrink _ _ _ _ _ (sub_le_self x hu), sub_sub, add_comm t]

omit hF hG

open Filter _root_.Topology in
private lemma slope0 {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ) (t : ℝ) :
    Tendsto (fun δ => (callPayoff μ (t + δ) - callPayoff μ t) / δ)
      (𝓝[>] 0) (𝓝 (- μ.real (Ioi t))) := by
  have h := (callSecants_callPayoff hμ).right t
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h
  have ha : Tendsto (t + ·) (𝓝[>] 0) (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using! ((continuous_const (y := t)).add continuous_id').tendsto 0,
      mem_of_superset self_mem_nhdsWithin fun x hx => show t < t+x from lt_add_of_pos_right _ hx⟩
  simpa only [Function.comp_def, slope_def_field, add_sub_cancel_left] using h.comp ha

private lemma tail_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (t : ℝ)
    (h : ∀ δ, 0 ≤ δ → callPayoff μ δ = callPayoff ν (t+δ)) :
    μ.real (Ioi 0) = ν.real (Ioi t) := by
  rw [← neg_inj]
  refine tendsto_nhds_unique (slope0 hμ 0) ((slope0 hν t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [zero_add, h δ hδ.le, h 0 le_rfl, add_zero]

private lemma tail_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (h : ∀ δ, callPayoff ν δ - callPayoff ν 0 ≤ callPayoff μ δ - callPayoff μ 0) :
    μ.real (Ioi 0) ≤ ν.real (Ioi 0) := by
  refine neg_le_neg_iff.mp (le_of_tendsto_of_tendsto (slope0 hν 0) (slope0 hμ 0) ?_)
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  exact div_le_div_of_nonneg_right (h _) hδ.le

variable {A B D : S(X)}

/-- Nonpositive tail, i.e. mass with no loss. -/
def miss (A B : S(X)) : ℝ := len C X - (singLaw A B (aid _)).real (Ioi 0)

include hF hG in
lemma miss_grow :
    miss (grow F G f t) G = len C Y - (singLaw F G f).real (Ioi t) := by
  rw [miss, tail_eq (singLaw_integrable (l1_grow f t hF hG) hG _)
    (singLaw_integrable hF hG f) t (fun _ => call_grow f t hF hG)]

include hF hG in
lemma miss_shrink :
    miss F (shrink F G f t) = len C X - (singLaw F G f).real (Ioi t) := by
  rw [miss, tail_eq (singLaw_integrable hF (l1_shrink f t hF hG) _)
    (singLaw_integrable hF hG f) t (fun _ => call_shrink f t hF hG)]

lemma lawAid : singLaw A B (aid _) = A.diffLaw B := by
  rw [singLaw, pairSingLaw_aid]; rfl

variable (ha : A.L1) (hb : B.L1)
include ha hb

lemma call_zero (hle : B ≤ A) :
    singCall A B (aid _) 0 = A.mean - B.mean := by
  have h : B.addConst 0 = B := Score.ext (funext fun t => by rw [Score.ge_addConst, sub_zero])
  rw [singCall, lawAid, Score.callPayoff_diffLaw ha hb, h, sup_eq_left.mpr hle]

lemma miss_triangle (hd : D.L1) (hle : B ≤ A) (hle' : D ≤ B) :
    miss A D ≤ miss A B ∧ miss A D ≤ miss B D := by
  have eq : singCall A D (aid _) 0 = singCall A B (aid _) 0 + singCall B D (aid _) 0 := by
    rw [call_zero ha hd (hle'.trans hle), call_zero ha hb hle, call_zero hb hd hle']
    ring
  unfold miss
  constructor
  · refine sub_le_sub_left (tail_le (singLaw_integrable ha hb _) (singLaw_integrable ha hd _) ?_) _
    intro δ
    have h := singCall_seq ha hb hd (aid _) (aid _) δ 0
    rw [Mor.aid_seq, add_zero] at h
    unfold singCall at eq h
    linarith
  · refine sub_le_sub_left (tail_le (singLaw_integrable hb hd _) (singLaw_integrable ha hd _) ?_) _
    intro δ
    have h := singCall_seq ha hb hd (aid _) (aid _) 0 δ
    rw [Mor.aid_seq, zero_add] at h
    unfold singCall at eq h
    linarith

omit ha hb
include hF hG

lemma eq_grow {L : S(Y)} (hL : L.L1) (h : G ≤ L) (hc : f.ScoreCost F L t)
    (he : singCall L G (aid _) 0 = singCall F G f t) :
    grow F G f t = L := by
  have ha := l1_grow f t hF hG
  refine Score.eq_of_le_of_mean_ge ha hL (grow_le h hc) ?_
  have eq := call_grow f t hF hG le_rfl
  rw [add_zero, ← he, call_zero ha hG (le_grow F G f t), call_zero hL hG h] at eq
  linarith

lemma eq_shrink {L : S(X)} (hL : L.L1) (h : L ≤ F) (hc : f.ScoreCost L G t)
    (he : singCall F L (aid _) 0 = singCall F G f t) :
    shrink F G f t = L := by
  have ha := l1_shrink f t hF hG
  symm
  refine Score.eq_of_le_of_mean_ge hL ha (le_shrink h hc) ?_
  have eq := call_shrink f t hF hG le_rfl
  rw [add_zero, ← he, call_zero hF ha (shrink_le F G f t), call_zero hF hL h] at eq
  linarith

end SingEnv
end OAI.NumberTheory.Langlands

/-! ## Spectators and square tails

If two tensor legs are covered by g via clean precompositions,
the unpaid mass squares as upper bound for that of g.
Dual statement for postcompositions.
-/

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set
open scoped Ac

namespace SingEnv

local notation "S(" X ")" => Score (Sb X)

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [Tensor C] [TensorMeasured C]
  {X Y Z : C} {F : S(X)} {G : S(Y)} {H : S(Z)}

lemma _root_.OAI.NumberTheory.Langlands.Score.L1.tensor_Sb (hF : F.L1) (hG : G.L1) : (F.tensor G).L1 :=
  (hF.mapScore (Sb.pair X Y).leftHom).add (hG.mapScore (Sb.pair X Y).rightHom)

private lemma tenMono {A : S(X)} {B : S(Y)} (ha : F ≤ A) (hb : G ≤ B) :
    F.tensor G ≤ A.tensor B := (Sb.pair X Y).tensor_mono ha hb

variable [SingAPI C] (hF : F.L1) (hG : G.L1) (hH : H.L1) (f : Mor X Y) (t : ℝ)

lemma spectator' (F : S(X)) (G : S(Y)) (H : S(Z)) (f : Mor X Y) (t : ℝ) :
    singCall (H.tensor F) (H.tensor G) (Z ◁ₐ f) t = len C Z * singCall F G f t := by
  rw [← singCall_spectator F G H, singCall, singCall, singLaw_tensor, singLaw_tensor,
    Measure.conv_comm]

include hF hG hH

lemma grow_right :
    grow (F.tensor H) (G.tensor H) (f ▷ₐ Z) t =
      (grow F G f t).tensor H := by
  refine eq_grow _ _ (hF.tensor_Sb hH) (hG.tensor_Sb hH)
    ((l1_grow f t hF hG).tensor_Sb hH) ?_ ?_ ?_
  · exact tenMono (le_grow F G f t) le_rfl
  · simpa only [add_zero] using (cost_grow F G f t).tensor (Mor.aid_scoreCost H)
  · rw [← tMap_aid, singCall_spectator, singCall_spectator,
      call_grow f t hF hG le_rfl, add_zero]

lemma grow_left :
    grow (H.tensor F) (H.tensor G) (Z ◁ₐ f) t =
      H.tensor (grow F G f t) := by
  refine eq_grow _ _ (hH.tensor_Sb hF) (hH.tensor_Sb hG)
    (hH.tensor_Sb (l1_grow f t hF hG)) ?_ ?_ ?_
  · exact tenMono le_rfl (le_grow F G f t)
  · simpa only [zero_add] using (Mor.aid_scoreCost H).tensor (cost_grow F G f t)
  · rw [← tMap_aid, spectator', spectator',
      call_grow f t hF hG le_rfl, add_zero]

lemma shrink_right :
    shrink (F.tensor H) (G.tensor H) (f ▷ₐ Z) t =
      (shrink F G f t).tensor H := by
  refine eq_shrink _ _ (hF.tensor_Sb hH) (hG.tensor_Sb hH)
    ((l1_shrink f t hF hG).tensor_Sb hH) ?_ ?_ ?_
  · exact tenMono (shrink_le F G f t) le_rfl
  · simpa only [add_zero] using (cost_shrink F G f t).tensor (Mor.aid_scoreCost H)
  · rw [← tMap_aid, singCall_spectator, singCall_spectator,
      call_shrink f t hF hG le_rfl, add_zero]

lemma shrink_left :
    shrink (H.tensor F) (H.tensor G) (Z ◁ₐ f) t =
      H.tensor (shrink F G f t) := by
  refine eq_shrink _ _ (hH.tensor_Sb hF) (hH.tensor_Sb hG)
    (hH.tensor_Sb (l1_shrink f t hF hG)) ?_ ?_ ?_
  · exact tenMono le_rfl (shrink_le F G f t)
  · simpa only [zero_add] using (Mor.aid_scoreCost H).tensor (cost_shrink F G f t)
  · rw [← tMap_aid, spectator', spectator',
      call_shrink f t hF hG le_rfl, add_zero]

omit hF hG hH

omit [Tensor C] [TensorMeasured C] in
private lemma miss_rep {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
    {D : Grid Ω (Sb X)} {A B : S(X)} {a b : Ω → ℝ}
    (ha : D.Realizes A a) (hb : D.Realizes B b) :
    miss A B = D.law.real {x | a x ≤ b x} := by
  have h : (fun x => a x - b x) ⁻¹' Ioi 0 = {x | a x ≤ b x}ᶜ := by ext; simp
  have hm : Measurable fun x => a x - b x := ha.meas.sub hb.meas
  rw [miss, lawAid, ha.diffLaw hb, measureReal_def,
    Measure.map_apply hm measurableSet_Ioi, h, ← measureReal_def,
    measureReal_compl (measurableSet_le ha.meas hb.meas), D.total, Sb.rk_top]
  ring

lemma miss_sup (A B : S(X)) :
    miss (A.tensor B ⊔ B.tensor A) (B.tensor B) = miss A B ^ 2 := by
  let P := Sb.pair X X
  have ha := A.realizes_fst B
  have hb := A.realizes_snd B
  rw [miss_rep ((ha.tensor P hb).sup (hb.tensor P ha)) (hb.tensor P hb),
    P.law_tensorGrid, miss_rep ha hb]
  let s : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have h : {p : (ℝ × ℝ) × (ℝ × ℝ) |
      max (p.1.1 + p.2.2) (p.1.2 + p.2.1) ≤ p.1.2 + p.2.2} = s ×ˢ s := by
    ext; simp [s]
  rw [h, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, sq]
  rfl

lemma miss_inf (A B : S(X)) :
    miss (A.tensor A) (B.tensor A ⊓ A.tensor B) = miss A B ^ 2 := by
  let P := Sb.pair X X
  have ha := A.realizes_fst B
  have hb := A.realizes_snd B
  rw [miss_rep (ha.tensor P ha) ((hb.tensor P ha).inf (ha.tensor P hb)),
    P.law_tensorGrid, miss_rep ha hb]
  let s : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have h : {p : (ℝ × ℝ) × (ℝ × ℝ) |
      p.1.1 + p.2.1 ≤ min (p.1.2 + p.2.1) (p.1.1 + p.2.2)} = s ×ˢ s := by
    ext; simp [s]
  rw [h, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, sq]
  rfl

include hF hG hH

lemma row (g : Mor Z (Y ⊗ₒ Y))
    {l : Mor (X ⊗ₒ Y) Z} {r : Mor (Y ⊗ₒ X) Z}
    (hl : l.ScoreCost (F.tensor G) H 0) (hr : r.ScoreCost (G.tensor F) H 0)
    (el : l ≫ₐ g = f ▷ₐ Y) (er : r ≫ₐ g = Y ◁ₐ f) :
    len C Y ^ 2 - (singLaw H (G.tensor G) g).real (Ioi t) ≤
      (len C Y - (singLaw F G f).real (Ioi t)) ^ 2 := by
  let A := grow F G f t
  let D := grow H (G.tensor G) g t
  have h := le_grow H (G.tensor G) g t
  have c := cost_grow H (G.tensor G) g t
  have hj : A.tensor G ⊔ G.tensor A ≤ D := by
    unfold A
    rw [← grow_right hF hG hG, ← grow_left hF hG hG]
    refine sup_le (grow_le h ?_) (grow_le h ?_)
    · simpa only [el, zero_add] using hl.seq c
    · simpa only [er, zero_add] using hr.seq c
  have hA : A.L1 := l1_grow f t hF hG
  have hB := hG.tensor_Sb hG
  rw [sq (len C Y), ← len_tObj, ← miss_grow g t hH hB, ← miss_grow f t hF hG, ← miss_sup]
  exact (miss_triangle (l1_grow g t hH hB) ((hA.tensor_Sb hG).sup (hG.tensor_Sb hA))
    hB hj ((tenMono (le_grow F G f t) le_rfl).trans le_sup_left)).2

lemma col (g : Mor (X ⊗ₒ X) Z)
    {l : Mor Z (Y ⊗ₒ X)} {r : Mor Z (X ⊗ₒ Y)}
    (hl : l.ScoreCost H (G.tensor F) 0) (hr : r.ScoreCost H (F.tensor G) 0)
    (el : g ≫ₐ l = f ▷ₐ X) (er : g ≫ₐ r = X ◁ₐ f) :
    len C X ^ 2 - (singLaw (F.tensor F) H g).real (Ioi t) ≤
      (len C X - (singLaw F G f).real (Ioi t)) ^ 2 := by
  have h := shrink_le (F.tensor F) H g t
  have c := cost_shrink (F.tensor F) H g t
  let A := shrink F G f t
  have hj : shrink (F.tensor F) H g t ≤ A.tensor F ⊓ F.tensor A := by
    unfold A
    rw [← shrink_right hF hG hF, ← shrink_left hF hG hF]
    refine le_inf (le_shrink h ?_) (le_shrink h ?_)
    · simpa only [el, add_zero] using c.seq hl
    · simpa only [er, add_zero] using c.seq hr
  have hA := l1_shrink f t hF hG
  have b := hF.tensor_Sb hF
  rw [sq (len C X), ← len_tObj, ← miss_shrink g t b hH, ← miss_shrink f t hF hG, ← miss_inf]
  exact (miss_triangle b ((hA.tensor_Sb hF).inf (hF.tensor_Sb hA)) (l1_shrink g t b hH)
    (inf_le_left.trans (tenMono (shrink_le F G f t) le_rfl)) hj).1

end OAI.NumberTheory.Langlands.SingEnv
