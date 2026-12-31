module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadClear
public import OAI.NumberTheory.Langlands.Row.RowTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LossMove
import OAI.NumberTheory.Langlands.RectReads

/-!
# Lower bound by filtering specialized cuts

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Arith MeasureTheory

namespace AddSlices

variable {R : Arith} [R.Coherent] {X Z Y : Row R.B}
    {v : R.Place} {s : Specialization v} [s.Good]
    {ι : Type} [Fintype ι]

/-- Filtered comparison after tensoring with a noise flag.

The second property ensures that the right side of the inequality in
the first property is a lossless specialization.
-/
structure Slice (x : ι → X.bdl.Cut) (y : ι → Y.bdl.Cut)
    (e : (X * Z).Iso Y) (N : Score Z.bdl.Cut) (δ : ℝ) : Prop where
  lower (i) {a b} : b ≤ a + δ →
    e.bdlGen.sub ((X.axes Z).rect (x i) (N.ge a)) ≤
      y i ⊔ e.bdlGen.sub ((X.axes Z).right (N.ge b))
  cross (i) : ∃ (f : (X * Z).Iso Y) (w : X.bdl.Cut),
    f.bdlGen.sub ((X.axes Z).left w) = y i ∧
    ∀ b, f.bdlGen.sub ((X.axes Z).right (N.ge b)) =
      e.bdlGen.sub ((X.axes Z).right (N.ge b))

omit [s.Good] in
lemma deficit_eq (hv : v.weight = 1) (d) (A : R.Bundle) (x : ι → A.Cut) :
    s.deficitAt v.len d A x = d * rk (⨆ i, x i) - rk (s.added d A x) := by
  unfold Specialization.deficitAt
  simp only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_true]
  rw [Place.len, hv, div_one]
  rfl

private lemma read_added (hv : v.weight = 1) (d : PosReal)
    {G : Grid ℝ Z.bdl.Cut} (hr : s.ReadDeficit v.len X.bdl Z.bdl G)
    {f : ℝ → ι → X.bdl.Cut} {x : ι → (X * Z).bdl.Cut}
    (hx : ∀ i, (X.bdl.reader Z.bdl G).Reads (fun t => f t i) (x i))
    (e : (X * Z).Iso Y) :
    Integrable (fun t => rk (s.added d X.bdl (f t))) G.law ∧
      rk (s.added d Y.bdl (fun i => e.bdlGen.sub (x i))) =
        ∫ t, rk (s.added d X.bdl (f t)) ∂G.law := by
  have ha := RectReader.reads_iSup hx
  obtain ⟨hi,he⟩ := hr d (f := f) hx
  have ke :
      s.deficitAt v.len d Y.bdl (fun i => e.bdlGen.sub (x i)) =
      s.deficitAt v.len d _ x :=
    s.deficitAt_push .total (Specialization.monicHere_iso _ _ _ e.bdlObj) d x
  have flip (A : R.Bundle) (u : ι → A.Cut) :
      rk (s.added d A u) = d * rk (⨆ i, u i) - s.deficitAt v.len d A u := by
    rw [deficit_eq hv, sub_sub_cancel]
  simp_rw [flip]
  have hi₁ : Integrable (fun t => (d:ℝ) * rk (⨆ i, f t i)) G.law :=
    ha.integrable.const_mul _
  refine ⟨hi₁.sub hi, ?_⟩
  rw [ke, ← map_iSup, IsoA.rk_sub, integral_sub hi₁ hi, integral_const_mul, ← he]
  rw [ha.rk_eq]
  rfl

variable [Nonempty ι]

omit [R.Coherent] [s.Good] in
private lemma added_const (d) (A : R.Bundle) (x) :
    s.added d A (fun _ : ι => x) = s.sp 0 d A x :=
  Finset.sup_const Finset.univ_nonempty _

private lemma slab (hv : v.weight = 1) (d : PosReal)
    (e : (X * Z).Iso Y) (x : ι → X.bdl.Cut)
    {N : Score Z.bdl.Cut} (hr : s.ReadDeficit v.len X.bdl Z.bdl N.grid)
    (a b : ℝ) :
    let top := (X.axes Z).right (N.ge b)
    let slice i := e.bdlGen.sub ((X.axes Z).rect (x i) (N.ge a) ⊔ top)
    rk (s.added d Y.bdl slice) - rk (s.sp 0 d Y.bdl (e.bdlGen.sub top)) =
      N.grid.law.real (Set.Ico a b) * rk (s.added d X.bdl x) := by
  dsimp only
  let D := X.bdl.reader Z.bdl N.grid
  have read t (u : X.bdl.Cut) :
      D.Reads (fun z => ⨆ _ : t ≤ z, u) ((X.axes Z).rect u (N.ge t)) := by
    rw [← N.cut_grid_Ici]
    exact D.reads_rect u (.Ici t)
  have ht := read b ⊤
  rw [IndepPair.rect,map_top,top_inf_eq] at ht

  obtain ⟨i₁,h₁⟩ := read_added hv d hr (fun _ : ι => ht) e
    (f := fun z _ => ⨆ _ : b ≤ z, ⊤)
  obtain ⟨i₂,h₂⟩ := read_added hv d hr (fun i => (read a (x i)).sup ht) e
    (f := fun z i => (⨆ _ : a ≤ z, x i) ⊔ ⨆ _ : b ≤ z, ⊤)

  rw [added_const] at h₁
  rw [h₁,h₂,← integral_sub i₂ i₁,← smul_eq_mul,← integral_indicator_const _ measurableSet_Ico]
  refine integral_congr_ae (.of_forall fun z => ?_)
  by_cases hb : b ≤ z
  · simp [hb,Set.indicator,hb.not_gt]
  · by_cases ha : a ≤ z <;>
      simp [ha,hb,Set.indicator,not_le.mp hb,added_const,rk_sb_bot]

private lemma cross_eq (d : PosReal) (e : (X * Z).Iso Y)
    (x : X.bdl.Cut) (z : Z.bdl.Cut) :
    let l := e.bdlGen.sub ((X.axes Z).left x)
    let r := e.bdlGen.sub ((X.axes Z).right z)
    s.sp 0 d Y.bdl (l ⊔ r) = s.sp 0 d Y.bdl l ⊔ s.sp 0 d Y.bdl r := by
  dsimp only
  have h (u) : s.sp 0 d Y.bdl (e.bdlGen.sub u) =
      ((v.reduce 0 d).map e.bdlObj.hom).push (s.sp 0 d (X * Z).bdl u) :=
    s.sp_push (Specialization.monicHere_iso _ _ _ e.bdlObj) ..
  rw [← map_sup,h,h,h,← Mor.push_sup]
  apply congrArg
  rw [Sb.pair_left,Sb.pair_right,← Sb.tensor_top,← Sb.top_tensor]
  exact s.sp_cross ..

private lemma span {L : Type} [Lattice L] [Ranked L] {x a b c : L}
    (hba : b ≤ a) (ha : x ≤ a) (hb : x ≤ c ⊔ b) :
    rk x - rk b ≤ rk (c ⊓ a) - rk (c ⊓ b) := by
  have hz := le_inf hb ha
  have hi : (c ⊓ a) ⊓ b = c ⊓ b := by rw [inf_assoc, inf_eq_right.mpr hba]
  have hr := rk_sup_add_rk_inf (c ⊓ a) b
  rw [hi] at hr
  rw [sup_comm, sup_inf_assoc_of_le _ hba, sup_comm] at hz
  linarith only [rk_mono hz,hr]

private lemma telescope (μ : Measure ℝ) [IsFiniteMeasure μ] {δ c d : ℝ} (hδ : 0 < δ)
    (f : ℝ → ℝ) (h : ∀ a, μ.real (Set.Ico a (a+δ)) * c ≤ f a - f (a+δ))
    (hf : ∀ a, f a ∈ Set.Icc 0 d) :
    μ.real Set.univ * c ≤ d := by
  have h' (a : ℝ) (n : ℕ) :
      μ.real (Set.Ico a (a+n*δ)) * c ≤ f a - f (a+n*δ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hab : a ≤ a+n*δ := le_add_of_nonneg_right (by positivity)
      rw [Nat.cast_succ, add_mul,one_mul, ← add_assoc,
        ← Set.Ico_union_Ico_eq_Ico hab (le_add_of_nonneg_right hδ.le),
        measureReal_union (Set.disjoint_left.mpr fun _ x y => x.2.not_ge y.1)
          measurableSet_Ico, add_mul]
      exact (add_le_add ih (h _)).trans_eq (sub_add_sub_cancel ..)
  have hm : Monotone (fun n : ℕ => Set.Ico (-(n*δ)) (n*δ)) := by
    intro n m h
    have le := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) hδ.le
    exact Set.Ico_subset_Ico (neg_le_neg le) le
  have hu : (⋃ n : ℕ, Set.Ico (-(n*δ)) (n*δ)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt (|x| / δ)
    obtain ⟨hx,hx'⟩ := abs_lt.mp ((div_lt_iff₀ hδ).mp hn)
    exact Set.mem_iUnion.mpr ⟨n,hx.le,hx'⟩
  rw [← hu]
  have ht := (ENNReal.tendsto_toReal (by finiteness)).comp
    (tendsto_measure_iUnion_atTop (μ := μ) hm)
  apply le_of_tendsto (ht.mul_const c)
  refine .of_forall fun n => ?_
  have hs := h' (-(n*δ)) (n+n)
  rw [Nat.cast_add, add_mul, neg_add_cancel_left] at hs
  exact hs.trans ((sub_le_self _ (hf _).1).trans (hf _).2)

lemma Slice.added (hv : v.weight = 1) (d : PosReal)
    {x : ι → X.bdl.Cut} {y : ι → Y.bdl.Cut} {e : (X * Z).Iso Y}
    {N : Score Z.bdl.Cut} {δ : ℝ} (h : Slice x y e N δ)
    (hr : s.ReadDeficit v.len X.bdl Z.bdl N.grid) (hδ : 0 < δ) :
    Z.dim * rk (s.added d X.bdl x) ≤ rk (s.added d Y.bdl y) := by
  let mark a := e.bdlGen.sub ((X.axes Z).right (N.ge a))
  have m : Antitone mark :=
    fun _ _ le => e.bdlGen.sub.monotone (OrderHomClass.mono _ (N.ge_antitone le))
  rw [← Row.rank_bdl, ← Bundle.grid_mass N.grid]
  let sp := s.sp 0 d Y.bdl
  let g := s.added d Y.bdl y
  have sm := s.sp_mono 0 d Y.bdl
  refine telescope _ hδ (fun a => rk (g ⊓ sp (mark a))) ?_
    (fun _ => ⟨(rk_sb_bot).symm.trans_le (rk_mono bot_le),rk_mono inf_le_left⟩)
  intro a
  let b := a + δ
  have le : mark b ≤ mark a := m (le_add_of_nonneg_right hδ.le)
  rw [← slab hv d e x hr a b]
  refine span (sm le) (Finset.sup_le fun i _ => sm ?_) (Finset.sup_le fun i hi => ?_)
  · simp only [map_sup]
    exact sup_le (e.bdlGen.sub.monotone inf_le_right) le
  · apply le_trans (sm (show _ ≤ y i ⊔ mark b from ?_))
    · obtain ⟨f,w,hf,hn⟩ := h.cross i
      have hc := cross_eq (s := s) d f w (N.ge b)
      dsimp only at hc
      rw [hf,hn] at hc
      exact hc.le.trans (sup_le_sup_right (Finset.le_sup (f := fun i => sp (y i)) hi) _)
    · simp only [map_sup]
      exact sup_le (h.lower i le_rfl) le_sup_right

open scoped RankMetric
open Filter _root_.Topology

/-- loss is at least that of the family above in specialized rank,
provided equal generic span and a capturing window below. -/
lemma loss (hv : v.weight = 1)
    {x : ℝ → ι → X.bdl.Cut} {y : ι → Y.bdl.Cut} {e : (X * Z).Iso Y}
    {N : Score Z.bdl.Cut} {z : ℝ}
    (h : ∀ δ, 0 < δ → Slice (x (z+2*δ)) y e N δ)
    (hr : s.ReadDeficit v.len X.bdl Z.bdl N.grid) (hZ : Z.dim = 1)
    (hc : ∀ i, Continuous (fun t => x t i))
    (hrk : rk (⨆ i, x z i) = rk (⨆ i, y i))
    {d} (hx : s.Captured v.len d X.bdl (x z)) :
    s.loss Y.bdl y ≤ s.loss X.bdl (x z) := by
  rw [← s.lossAt_len,← s.lossAt_len,hx.loss]
  refine ciSup_le fun a => le_trans ?_ (hx a)
  rw [deficit_eq hv,deficit_eq hv,hrk]
  apply sub_le_sub_left
  have hc' : Continuous (fun t => rk (s.added a X.bdl (x t))) := by
    refine continuous_rk.comp ?_
    exact Continuous.finset_sup_apply fun i _ => (s.continuous_sp ..).comp (hc i)
  have ht : Tendsto (fun δ => z+2*δ) (𝓝[>] 0) (𝓝 z) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun δ => z+2*δ) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)
  refine le_of_tendsto ((hc'.tendsto z).comp ht) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  simpa [hZ] using (h δ hδ).added hv a hr hδ

end AddSlices

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
