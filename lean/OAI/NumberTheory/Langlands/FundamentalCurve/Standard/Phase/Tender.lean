module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Drowse
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMesh.Mesh
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.WaveHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Thin bars tender
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open MeasureTheory.Langlands

open ArithmeticIntersections Arith Tower _root_.MeasureTheory
open scoped ENNReal

variable {B : Base} {T : Tower B}

def Budget (t : Set T.K → ℝ) :=
  ∀ (q : LieQuotient T.K) (M : ThinMesh q.G),
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      ∑ i, max (t (q.proj ⁻¹' M.cell n i)) 0 ≤ K * (n+1)

namespace Budget
variable {f g : Set T.K → ℝ}

lemma mode (h : Budget f) (l : ∀ e, Thin e → g e ≤ f e) : Budget g := by
  intro q M
  obtain ⟨_,a,b⟩ := h q M
  exact ⟨_,a,fun n => le_trans (Finset.sum_le_sum (fun i _ => max_le_max
    (l _ (Through.of q (M.thin n i).hasThinBoundary).thin) le_rfl)) (b n)⟩

lemma add (h : Budget f) (k : Budget g) : Budget (fun e => f e + g e) := by
  intro q M
  obtain ⟨_,a,b⟩ := h q M
  obtain ⟨_,c,d⟩ := k q M
  refine ⟨_,add_nonneg a c, fun n => ?_⟩
  rw [add_mul]
  apply le_trans _ (add_le_add (b n) (d n))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => max_le (add_le_add (le_max_left ..) (le_max_left ..))
    (add_nonneg (le_max_right ..) (le_max_right ..))

lemma scale (h : Budget f) {x} (p : 0 ≤ x) : Budget (fun e => x * f e) := by
  intro q M
  obtain ⟨_,a,b⟩ := h q M
  refine ⟨_,mul_nonneg p a,fun n => ?_⟩
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (b n) p)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => max_le (mul_le_mul_of_nonneg_left (le_max_left ..) p)
    (mul_nonneg p (le_max_right ..))

lemma haar : Budget (fun e : Set T.K => (haarProb T.K).real e) := by
  intro q M
  refine ⟨1,zero_le_one,fun n => ?_⟩
  simp only [max_eq_left measureReal_nonneg]
  rw [← measureReal_iUnion_fintype ?_ (fun i =>
        (Through.of q (M.thin n i).hasThinBoundary).measurableSet),
      ← Set.preimage_iUnion,M.cover]
  · simp
  · exact fun i j h => (M.pairwise n h).preimage _

end Budget

namespace Beat

variable (b : Beat)

lemma mass_budget : Budget (fun e : Set T.K => (b.bark e).mass) :=
  (Budget.haar.scale b.pos.le).mode (fun _ h => (b.mass h.measurableSet).le)

lemma moment_budget : Budget (fun e : Set T.K => (b.bark e).moment) :=
  ((b.mass_budget (T := T)).scale (show 0 ≤ (2 : ℝ) by norm_num)).mode
    (fun _ h => b.moment h.measurableSet)

structure Tender (A : T.Atlas) : Prop where
  ok {e} : Thin e → ∀ w, A.label.SlotOK w (b.bark e)
  budget : Budget (fun e => (A.label.slots.slot 2 (b.bark e)).deg)

lemma pull (q : LieQuotient T.K) {e} (m : MeasurableSet e) :
    b.bark (q.proj ⁻¹' e) = (b.bark e).pull q.proj := by
  ext z
  change b.bark _ z = b.bark e (TimeGroup.map q.proj z)
  rw [b.coe (e := q.proj ⁻¹' e) (m.preimage q.proj.continuous.measurable),b.coe m]
  rfl

variable [B.Valid] [T.Valid] (A : T.Atlas) [A.Valid]
variable [SecondCountableTopology T.K]

section

variable [B.R.NeutralTensor] [T.high.CompactLaws] [T.high.ContactLaws]
omit [B.Valid] in
lemma height (s : A.label.HasSlots) {f} (o : A.label.SlotOK 2 f) (u : f.mass < 2) :
    (A.label.slots.slot 2 f).deg ≤ A.tape.mult * (A.label.source.height 2 f).toReal := by
  let X := A.tape.T 2
  let Y := A.label.slots.slot 2 f
  let g := A.label.eval 2 f
  have e := B.R.deg_exact ⟨g.ker.incl_monic,g.exact_ker,s.valid.eval_epic o u⟩
  change X.deg = _ + Y.deg at e
  erw [(A.tapeValid.neutral (show (0:ℝ) ≤ 2 by norm_num)).deg] at e
  have d := (X.rational_ker Y g).d_eq
  rw [X.sat_ker, generic_kernel A.isTape s o u] at d
  rw [KernelSource.height_of_nonneg _ (by norm_num)]
  erw [d, ENNReal.toReal_div, ← EReal.coe_neg]
  change Y.deg ≤ _ * (_ / (ENNReal.ofReal A.tape.mult).toReal)
  rw [ENNReal.toReal_ofReal A.tapeValid.mult_pos.le,mul_div_cancel₀ _ A.tapeValid.mult_pos.ne']
  rw [← eq_neg_of_add_eq_zero_right e.symm]
  simp [ENNReal.toReal_ofReal']

end

variable [JetLevelAPI] [Ambient B.R] [HaveMesh]
    [ModesTheory.{0}] [HaveTapeTransfer]

/-- At any Lie-level cell, full height is bounded by energy + twice the moment. -/
lemma high (fit : b.t ≤ 1/50) {q : LieQuotient T.K} {e : Set q.G} (h : HasThinBoundary e) :
    let g := b.bark (q.proj ⁻¹' e)
    (∀ w, A.label.SlotOK w g) ∧
    (A.label.source.height 2 g).toReal - 2 * g.moment ≤
      (modeEnergy (T.motion q).retainedᶜ (T.motion q).law (b.bark e).signal).toReal := by
  intro g
  let f := b.bark e
  let l : A.tape.Label q.G := A.proj (.lie q)
  have p : l.Phase (T.motion q) := A.phase q
  have m := h.measurableSet
  have u : f.mass < 2 := (b.mass_le m).trans_lt (by norm_num)
  have a := p.affine.modeEnergy p.spectral_energy
  have fin := ((HaveMesh.box_lie q).regular h (b.isBox m) b.short).2
  have r : l.Regular f :=
    (p.energy_ne_top _).mp ((p.affine.finite_iff_signal u).mp
      ((a.finite_iff_signal u).mpr fin))
  have j := A.isTape.jetMap_lie q
  have eq : g = f.pull q.proj := b.pull q m
  constructor
  · intro w
    refine ⟨eq ▸ A.isTape.firm_pull_lie r,.inr ⟨b.box fit,?_⟩⟩
    rw [profile]
    exact b.mono (Through.of q h).measurableSet .univ (Set.subset_univ _)
  · rw [eq, f.moment_pull _ q.proj_surjective]
    have : A.label.source.height 2 (f.pull q.proj) = l.source.height 2 f := by
      rw [KernelSource.height_of_nonneg _ (by norm_num),KernelSource.height_of_nonneg _ (by norm_num)]
      exact congrArg (fun x => (- (A.tape.T 2).d x).toENNReal / ENNReal.ofReal A.tape.mult)
        (j.kernel 2 f)
    rw [this,a.sub_eq_cost u fin,poleCost_signal]
    exact sub_le_self _ (mul_nonneg f.mass_nonneg f.moment_nonneg)

lemma tender [T.high.CompactLaws] [T.high.ContactLaws]
    (s : A.label.HasSlots) (fit : b.t ≤ 1/50) : b.Tender A := by
  have ok {e} (h : Thin e) : ∀ w, A.label.SlotOK w (b.bark e) := by
    obtain ⟨_,_,h,rfl⟩ := h
    exact (b.high A fit h).1
  have h : Budget (fun e => (A.label.source.height 2 (b.bark e)).toReal - 2 * (b.bark e).moment) := by
    intro q M
    obtain ⟨K,c,t⟩ := (HaveMesh.box_lie q).mesh M 0 b.t 1 b.pos b.short
    exact ⟨K,c, fun n => le_trans (Finset.sum_le_sum fun i _ => max_le
      ((b.high A fit (M.thin n i).hasThinBoundary).2) ENNReal.toReal_nonneg)
        (t _ _ (fun i => b.isBox (M.thin n i).measurableSet))⟩
  refine ⟨ok,((h.add (b.moment_budget.scale (by norm_num : (0:ℝ) ≤ 2))).scale A.tapeValid.mult_pos.le).mode
    (fun e h => ?_)⟩
  rw [sub_add_cancel]
  exact height A s (ok h 2) ((b.mass_le h.measurableSet).trans_lt (by norm_num))

end Beat
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
