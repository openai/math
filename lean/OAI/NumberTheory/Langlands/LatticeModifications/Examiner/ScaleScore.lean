module

public import OAI.NumberTheory.Langlands.LatticeModifications.Examiner
import OAI.NumberTheory.Langlands.Normal.Spliced

/-!
# Scale-of-score lemma

Through one microscope and one (possibly large) width window, take a
finite family of generic scored cuts, and ask for a fee of each.
The length of the join of the resulting offers scales approximately
exponentially under simultaneous translation of the scores.
Needs a common independent Gaussian wire, encoded by an examiner.
The raw error is uniform relative to the natural budget; no restriction
on array size. This is the price-translation mechanism for Paper 4.

Main theorem: [MixAPI], Examiner.aggregate, using a numerical
hypothesis supplied eventually by [ScaleScoreAPI].
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Examiner

open CategoryTheory.Langlands

open scoped Ac

universe u

variable [GenericKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]
variable {m : Micro} {X : FB C} (e : Examiner m X)
variable {d : ℝ}

/-- A score shift implemented by shifting an input slice, with a budget. -/
private def Spent (c : ℝ) (F : ℝ → Sb (win d X)) (cost : ℝ) : Prop :=
  ∃ (T : ℝ) (_ : 0 ≤ T) (_ : cost = T * m.leafTail 0)
    (W : ℝ → Sb (win d e.B)) (_ : Monotone W),
    (∀ y, rk (W y) ≤ T * (gaussianReal 0 e.b).real (Set.Ici (m.peak ^ 2 - c - y))) ∧
     ∀ t, ((win d).map e.iso.hom).push (F t) =
       e.anchor.sliceMix d (fun y => W (y - t))

private theorem rk_push (S : Sb (win d X)) :
    rk (((win d).map e.iso.hom).push S) = rk S :=
  (len _).sb_push_monic ((win d).map_isIso e.iso.hom_isIso).monic S

variable {e} [Subsingleton (Eval C)] [MixAPI.{u}]

private theorem spent_bot (e : Examiner m X) (c : ℝ) : e.Spent (d := d) c (fun _ => ⊥) 0 :=
  ⟨0, le_rfl, (zero_mul _).symm, fun _ => ⊥, monotone_const, by simp,
    fun _ => (Mor.push_bot _).trans (e.anchor.sliceMix_good d).bot.symm⟩

variable {c : ℝ}

private theorem spent_sup {F G : ℝ → Sb (win d X)} {x y : ℝ}
    (h : e.Spent c F x) (k : e.Spent c G y) :
    e.Spent c (fun t => F t ⊔ G t) (x + y) := by
  obtain ⟨T,ht,rfl,W,mw,bw,w⟩ := h
  obtain ⟨U,hu,rfl,V,mv,bv,v⟩ := k
  refine ⟨T + U, add_nonneg ht hu, (add_mul ..).symm, fun i => W i ⊔ V i, mw.sup mv, ?_, ?_⟩
  · intro i
    rw [add_mul]
    refine le_trans ?_ (add_le_add (bw i) (bv i))
    rw [← rk_sup_add_rk_inf]
    exact le_add_of_nonneg_right ((len _).sb_nonneg _)
  · intro t
    rw [Mor.push_sup, w, v]
    exact ((e.anchor.sliceMix_good d).sup ..).symm

private theorem single (d : ℝ) {F : ℝ → Sb (gen C X)} (hf : e.Stamp F)
    {r W s : ℝ} (hW : 0 ≤ W) (hr : r ≤ W) (hs : -c ≤ s) :
    e.Spent c (fun t => genTail d r (F (s+t))) (W * rk (F 0)) := by
  obtain ⟨b⟩ := hf
  let R y := genTail d r (b.rem (s-y))
  have mo : Monotone R :=
    fun _ _ h => genTail_mono _ _ (b.anti (sub_le_sub_left h _))
  refine ⟨W*b.wt, mul_nonneg hW b.nonneg, by rw [b.full, mul_assoc], R, mo, ?_, ?_⟩
  · intro y
    rw [rk_genTail, b.part, ← mul_assoc]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (max_le ((min_le_left ..).trans hr) hW) b.nonneg
    · exact measureReal_mono (Set.Ici_subset_Ici.mpr (by linarith))
    · exact measureReal_nonneg
    · exact mul_nonneg hW b.nonneg
  · intro t
    have me : Monotone (fun y => R (y-t)) := fun _ _ h => mo (sub_le_sub_right h _)
    symm
    refine e.anchor.sliceMix_eq_of_le d (killed_win ..) me _ ?_ ?_
    · rw [rk_push, rk_genTail, b.full, e.law]
      unfold R
      have add y : m.peak ^ 2 + (s - (y - t)) = m.peak ^ 2 + (s+t) - y := by ring
      have ea : e.a + e.b = (m.peak ^ 2).toNNReal :=
        NNReal.eq (e.split.trans (Real.coe_toNNReal _ (sq_nonneg _)).symm)
      simp_rw [rk_genTail, b.part, add]
      rw [integral_const_mul, integral_const_mul, Normal.splice_gaussian, ea]
      exact le_rfl
    · intro y
      unfold R
      rw [show s - (y - t) = s+t-y by ring,
        ← genTail_push e.iso.hom_isIso.strictMono, ← genTail_tensor]
      exact genTail_mono _ _ (b.incl ..)

private theorem shift {F : ℝ → Sb (win d X)} {δ t cost : ℝ}
    (hf : e.Spent c F cost) (h : ScaleScoreBound m c δ) (ht : |t| ≤ c) :
    |rk (F t) - Real.exp (-t) * rk (F 0)| ≤ δ * cost := by
  obtain ⟨T,hT,rfl,W,mw,bw,w⟩ := hf
  rw [← rk_push e (F t), ← rk_push e (F 0), w, w, ← mul_assoc]
  simp_rw [sub_zero]
  exact h.rk (killed_win ..) e.law e.large e.split hT mw bw ht

public theorem aggregate (e : Examiner m X) {δ : ℝ} (h : ScaleScoreBound m c δ)
    (d : ℝ) {W : ℝ} (hW : 0 ≤ W)
    {ι : Type*} (l : Finset ι) (F : ι → ℝ → Sb (gen C X)) (hf : ∀ i ∈ l, e.Stamp (F i))
    (s r : ι → ℝ) (hs : ∀ i ∈ l, -c ≤ s i) (hr : ∀ i ∈ l, r i ≤ W)
    {t : ℝ} (ht : |t| ≤ c) :
    |rk (l.sup fun i => genTail d (r i) (F i (s i+t))) -
      Real.exp (-t) * rk (l.sup fun i => genTail d (r i) (F i (s i)))| ≤
        δ * W * ∑ i ∈ l, rk (F i 0) := by
  classical
  have ha : e.Spent c (fun t => l.sup fun i => genTail d (r i) (F i (s i+t)))
      (W * ∑ i ∈ l, rk (F i 0)) := by
    induction l using Finset.induction_on with
    | empty =>
      simp only [Finset.sup_empty, Finset.sum_empty, mul_zero]
      exact spent_bot ..
    | @insert i l hi ih =>
      simp only [Finset.forall_mem_insert] at hf hs hr
      simp only [Finset.sup_insert, Finset.sum_insert hi, mul_add]
      exact spent_sup (single d hf.1 hW hr.1 hs.1) (ih hf.2 hs.2 hr.2)
  rw [mul_assoc]
  simpa only [add_zero] using shift ha h ht

end OAI.NumberTheory.Langlands.LatticeModifications.Examiner
