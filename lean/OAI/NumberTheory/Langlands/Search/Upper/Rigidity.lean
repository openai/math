module

public import OAI.NumberTheory.Langlands.Search.Output
import OAI.NumberTheory.Langlands.DiffLaw
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreCall
import OAI.NumberTheory.Langlands.ScoreLimitBounded
import OAI.Probability.Langlands.Call
import OAI.Probability.Langlands.ConvexOrder.ConvexComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Equality rigidity

Good tests are closed under positive affine operations. Calls of their sum
and of their difference can only decrease, with unchanged means. Since the
sum of the two second moments cannot change, both laws are unchanged.
Thus whole pair laws are preserved. This identifies joins and lets us extend
the good class by joins.
-/

namespace OAI.NumberTheory.Langlands.Search.Upper.Rigidity

open Probability.Langlands
open Filter _root_.MeasureTheory

variable {I : Type} {U : UFrame I}
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]
  {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]
  {s : I → ℝ} {O : RankLimit U L s A}
  {R : (∀ i, Score (L i)) → Score M}

structure Valid (O : RankLimit U L s A) (R : (∀ i, Score (L i)) → Score M) : Prop where
  mass : den A = den M
  b : BasicSignal U O.score R

namespace Valid

variable (v : Valid O R) {f g : ∀ i, Score (L i)}

include v

omit [CutOK A] in
theorem bound (hf : U.SBounded f) : (R f).L2 := by
  obtain ⟨_,_,hf⟩ := hf
  exact (v.b.range hf).l2

theorem mean_le (hf : U.SBounded f) : (R f).mean ≤ (O.score f).mean := by
  apply integral_id_le_of_callPayoff_le (v.bound hf).l1
    (O.score_bounded hf).l2.l1 _ (v.b.call hf)
  simpa using v.mass.symm

theorem constant (a) : Good U O.score R (fun _ => .constant a) := by
  refine ⟨.constant a, ?_, ?_⟩
  · rw [O.score_constant, v.b.constant]
    apply Score.law_unique
    refine ⟨inferInstance, fun t => ?_⟩
    simp only [Score.law_real_Ici, Score.ge_constant]
    split
    · exact v.mass
    · simp
  · rintro g ⟨l,u,hg⟩ h
    have h' : ∀ᶠ i in U.f, (g i).InRange a u :=
      (hg.and h).mono fun _ h => ⟨h.2,h.1.2⟩
    rw [v.b.constant]
    exact (v.b.range h').1

omit [CutOK A] in
theorem congr (hf : Good U O.score R f) (h : ∀ᶠ i in U.f, f i = g i) :
    Good U O.score R g := by
  refine ⟨hf.bounded.congr h, ?_, ?_⟩
  · rw [← v.b.congr hf.bounded h, ((O.hasScore hf.bounded).congr h).score_eq,hf.law]
  · intro k hk le
    rw [← v.b.congr hf.bounded h]
    exact hf.mono hk ((h.and le).mono fun _ h => h.1.le.trans h.2)

theorem addConst (hf : Good U O.score R f) (a) :
    Good U O.score R (fun i => (f i).addConst a) := by
  refine ⟨hf.bounded.addConst a, ?_, ?_⟩
  · rw [O.score_addConst hf.bounded,v.b.addConst hf.bounded,
      ((R f).realizes.addConst a).law, ((O.score f).realizes.addConst a).law,
      Score.law_grid, Score.law_grid, hf.law]
  · intro g hg h
    have e : ∀ᶠ i in U.f, f i ≤ (g i).addConst (-a) :=
      h.mono fun _ hi t => by simpa using hi (t+a)
    have k := hf.mono (hg.addConst (-a)) e
    rw [v.b.addConst hg] at k
    rw [v.b.addConst hf.bounded]
    intro t
    simpa using k (t-a)

theorem scale (hf : Good U O.score R f) (a) :
    Good U O.score R (fun i => (f i).scale a) := by
  rcases le_or_gt a 0 with ha|ha
  · simp only [Score.scale_neg_or_zero _ ha]
    exact v.constant 0
  refine ⟨hf.bounded.scale a, ?_, ?_⟩
  · rw [O.score_scale hf.bounded, v.b.scale hf.bounded,
      ((R f).realizes.scale ha.le).law, ((O.score f).realizes.scale ha.le).law,
      Score.law_grid,Score.law_grid,hf.law]
  · intro g hg h
    have i := inv_pos.mpr ha
    have e : ∀ᶠ i in U.f, f i ≤ (g i).scale (a⁻¹) :=
      h.mono fun _ ht => by
        simpa [Score.scale_scale _ ha.le i.le, ha.ne'] using Score.scale_mono ht a⁻¹
    have k := hf.mono (hg.scale (a⁻¹)) e
    rw [v.b.scale hg] at k
    rw [v.b.scale hf.bounded]
    simpa [Score.scale_scale _ i.le ha.le, ha.ne'] using Score.scale_mono k a

theorem approx (hf : U.SBounded f)
    (app : ∀ a < (O.score f).mean, ∃ g, Good U O.score R g ∧
      (∀ᶠ i in U.f, g i ≤ f i) ∧ a < (O.score g).mean) : Good U O.score R f := by
  have sl := (v.bound hf).l1
  have ol := (O.score_bounded hf).l2.l1
  refine ⟨hf, ?_, ?_⟩
  · apply measure_ext_of_callPayoff sl ol
    intro t
    apply le_antisymm (v.b.call hf t)
    by_contra! gap
    obtain ⟨g,hg,h,hi⟩ := app ((O.score f).mean -
      (callPayoff (O.score f).law t - callPayoff (R f).law t)) (by linarith)
    have lo := Score.callPayoff_mono (v.bound hg.bounded).l1 sl (hg.mono hf h) t
    rw [hg.law] at lo
    have side := Score.callPayoff_sub_le (O.score_bounded hg.bounded).l2.l1 ol
      (O.score_mono hg.bounded hf h) t
    linarith
  · intro g hg h
    have kl := sl.inf (v.bound hg).l1
    apply inf_eq_left.mp
    apply Score.eq_of_le_of_mean_ge kl sl inf_le_left
    apply le_of_forall_lt_imp_le_of_dense
    intro a ha
    obtain ⟨k,hk,hkf,hi⟩ := app a (ha.trans_le (v.mean_le hf))
    have kg := hk.mono hg ((hkf.and h).mono fun _ h => h.1.trans h.2)
    have m := Score.mean_monotone (v.bound hk.bounded).l1 kl (le_inf (hk.mono hf hkf) kg)
    have low : a < (R k).mean := by simpa only [Score.mean,hk.law]
    exact low.le.trans m

omit v [CutOK A] in
theorem join_le (hf : Good U O.score R f) (hg : Good U O.score R g) :
    R f ⊔ R g ≤ R (f ⊔ g) :=
  have b := hf.bounded.sup hg.bounded
  sup_le (hf.mono b (.of_forall fun _ => le_sup_left))
    (hg.mono b (.of_forall fun _ => le_sup_right))

theorem mean_join (hf : Good U O.score R f) (hg : Good U O.score R g) :
    (R f ⊔ R g).mean ≤ (O.score f ⊔ O.score g).mean := by
  have b := hf.bounded.sup hg.bounded
  rw [← O.score_sup hf.bounded hg.bounded]
  exact (Score.mean_monotone ((v.bound hf.bounded).l1.sup (v.bound hg.bounded).l1)
    (v.bound b).l1 (join_le hf hg)).trans (v.mean_le b)

omit v [∀ i, CutOK (L i)] [CutOK A] [CutOK M] in
theorem mean_eq (hf : Good U O.score R f) : (R f).mean = (O.score f).mean := by
  rw [Score.mean,hf.law,Score.mean]

theorem add (hf : Good U O.score R f) (hg : Good U O.score R g) :
    R (f+g) = R f + R g := by
  have x := (v.bound hf.bounded).l1
  have y := (v.bound hg.bounded).l1
  have b := hf.bounded.add hg.bounded
  refine (Score.eq_of_le_of_mean_ge (x.add y) (v.bound b).l1
    (v.b.superadd hf.bounded hg.bounded) ((v.mean_le b).trans ?_)).symm
  rw [O.score_add hf.bounded hg.bounded, Score.mean_add x y,mean_eq hf,mean_eq hg,
    Score.mean_add (O.score_bounded hf.bounded).l2.l1 (O.score_bounded hg.bounded).l2.l1]

theorem convex_diff (hf : Good U O.score R f) (hg : Good U O.score R g) :
    ConvexOrder ((R f).diffLaw (R g)) ((O.score f).diffLaw (O.score g)) := by
  have x := (v.bound hf.bounded).l1
  have y := (v.bound hg.bounded).l1
  have X := (O.score_bounded hf.bounded).l2.l1
  have Y := (O.score_bounded hg.bounded).l2.l1
  refine ⟨inferInstance,inferInstance,Score.integrable_diffLaw x y,
    Score.integrable_diffLaw X Y, by simpa using v.mass.symm, ?_, ?_⟩
  · rw [Score.integral_id_diffLaw x y,Score.integral_id_diffLaw X Y,mean_eq hf, mean_eq hg]
  · intro t
    rw [Score.callPayoff_diffLaw x y, Score.callPayoff_diffLaw X Y,
      ← v.b.addConst hg.bounded, ← O.score_addConst hg.bounded]
    have k := v.addConst hg t
    exact sub_le_sub (v.mean_join hf k) (mean_eq k).ge

theorem convex_add (hf : Good U O.score R f) (hg : Good U O.score R g) :
    ConvexOrder (R f + R g).law (O.score f + O.score g).law := by
  have x := (v.bound hf.bounded).l1
  have y := (v.bound hg.bounded).l1
  have X := (O.score_bounded hf.bounded).l2.l1
  have Y := (O.score_bounded hg.bounded).l2.l1
  refine ⟨inferInstance,inferInstance,x.add y,X.add Y,by simpa using v.mass.symm, ?_, ?_⟩
  · change (R f + R g).mean = (O.score f + O.score g).mean
    rw [Score.mean_add x y, Score.mean_add X Y,mean_eq hf,mean_eq hg]
  · rw [← v.add hf hg,← O.score_add hf.bounded hg.bounded]
    exact v.b.call (hf.bounded.add hg.bounded)

end Valid

noncomputable def sq (μ : Measure ℝ) := ∫ x, x^2 ∂μ

theorem para {f g : Score M} (hf : f.L2) (hg : g.L2) :
    sq (f+g).law + sq (f.diffLaw g) = 2 * (sq f.law + sq g.law) := by
  simp only [sq,← Score.pair_self_eq_integral, ← Score.d2_sq_eq_diffLaw]
  rw [Score.add_pair_self hf hg, Score.d2_sq hf hg]
  ring


theorem strict {μ ν : Measure ℝ} (h : ConvexOrder μ ν)
    (y : Integrable (fun x => x^2) ν)
    (le : sq ν ≤ sq μ) : μ = ν :=
  h.eq_of_ge ((even_two : Even (2:ℕ)).strictConvexOn_pow (by decide)) y le

namespace Valid

variable (v : Valid O R) {f g : ∀ i, Score (L i)}
include v

theorem both (hf : Good U O.score R f) (hg : Good U O.score R g) :
    (R f + R g).law = (O.score f + O.score g).law ∧
      (R f).diffLaw (R g) = (O.score f).diffLaw (O.score g) := by
  have x := v.bound hf.bounded
  have y := v.bound hg.bounded
  have X := (O.score_bounded hf.bounded).l2
  have Y := (O.score_bounded hg.bounded).l2
  have e := para x y
  rw [hf.law,hg.law,← para X Y] at e
  have p := strict (v.convex_add hf hg) (X.add' Y)
  have n := strict (v.convex_diff hf hg) (Score.memLp_diffLaw X Y).integrable_sq
  rcases le_total (sq (O.score f + O.score g).law) (sq (R f + R g).law) with h|h
  · have eq := p h
    rw [eq] at e
    exact ⟨eq, n (by linarith)⟩
  · have eq := n (by linarith)
    rw [eq] at e
    exact ⟨p (by linarith),eq⟩

omit v in
theorem ext {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b : ℝ, 0 ≤ a → μ.map (fun p => a*p.1 + b*p.2) =
      ν.map (fun p => a*p.1 + b*p.2)) : μ = ν := by
  have all (a b : ℝ) :
      μ.map (fun p => a*p.1 + b*p.2) = ν.map (fun p => a*p.1 + b*p.2) := by
    rcases le_total 0 a with ha|ha
    · exact h _ _ ha
    have reflect := congrArg (Measure.map Neg.neg) (h (-a) (-b) (neg_nonneg.mpr ha))
    rw [Measure.map_map measurable_neg (by fun_prop),
      Measure.map_map measurable_neg (by fun_prop)] at reflect
    simpa only [Function.comp_def, neg_mul, ← neg_add,neg_neg] using reflect
  apply Measure.ext_of_charFunDual
  funext t
  have eq : ⇑t = fun p => t (1,0)*p.1 + t (0,1)*p.2 := by
    funext p
    have hp : p.1 • ((1,0) : ℝ × ℝ) + p.2 • (0,1) = p := by ext <;> simp
    exact (congrArg t hp.symm).trans (by rw [map_add,map_smul,map_smul]; simp [mul_comm])
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,eq, all]

theorem pair (hf : Good U O.score R f) (hg : Good U O.score R g) :
    (R f).pairLaw (R g) = (O.score f).pairLaw (O.score g) := by
  apply ext
  intro a b ha
  have x := ((R f).realizes_fst (R g)).scale ha
  have y := (R f).realizes_snd (R g)
  have X := ((O.score f).realizes_fst (O.score g)).scale ha
  have Y := (O.score f).realizes_snd (O.score g)
  have e (t) := v.both (v.scale hf a) (v.scale hg t)
  simp only [v.b.scale hf.bounded,v.b.scale hg.bounded,O.score_scale hf.bounded,
    O.score_scale hg.bounded] at e
  rcases le_total 0 b with hb|hb
  · have p := (e b).1
    rwa [(x.add (y.scale hb)).law, (X.add (Y.scale hb)).law,
      Score.law_pairGrid,Score.law_pairGrid] at p
  · have p := (e (-b)).2
    have h := neg_nonneg.mpr hb
    rw [x.diffLaw (y.scale h),X.diffLaw (Y.scale h),
      Score.law_pairGrid,Score.law_pairGrid] at p
    simpa using p

theorem join_law (hf : Good U O.score R f) (hg : Good U O.score R g) :
    (R f ⊔ R g).law = (O.score (f ⊔ g)).law := by
  rw [O.score_sup hf.bounded hg.bounded,
    (((R f).realizes_fst (R g)).sup ((R f).realizes_snd _)).law,
    (((O.score f).realizes_fst (O.score g)).sup ((O.score f).realizes_snd _)).law,
    Score.law_pairGrid, Score.law_pairGrid, v.pair hf hg]

theorem join (hf : Good U O.score R f) (hg : Good U O.score R g) :
    R (f ⊔ g) = R f ⊔ R g := by
  have b := hf.bounded.sup hg.bounded
  symm
  apply Score.eq_of_le_of_mean_ge ((v.bound hf.bounded).l1.sup (v.bound hg.bounded).l1)
    (v.bound b).l1 (join_le hf hg)
  simpa only [Score.mean, v.join_law hf hg] using v.mean_le b

theorem good_join (hf : Good U O.score R f) (hg : Good U O.score R g) :
    Good U O.score R (f ⊔ g) := by
  refine ⟨hf.bounded.sup hg.bounded, ?_, ?_⟩
  · rw [v.join hf hg, v.join_law hf hg]
  · intro k hk h
    rw [v.join hf hg]
    exact sup_le (hf.mono hk (h.mono fun _ hi => le_trans le_sup_left hi))
      (hg.mono hk (h.mono fun _ hi => le_trans le_sup_right hi))

end Valid

public theorem signal (mass : den A = den M) (b : BasicSignal U O.score R) :
    SearchSignal U O.score R :=
  have v : Valid O R := ⟨mass,b⟩
  { toBasicSignal := b
    good_constant := v.constant
    good_addConst := v.addConst
    good_scale := v.scale
    good_congr := v.congr
    good_sup := v.good_join
    good_approx := v.approx
    sup := v.join
    add := v.add
    pair := v.pair }

end OAI.NumberTheory.Langlands.Search.Upper.Rigidity
