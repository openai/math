module

public import OAI.NumberTheory.Langlands.Law.Pivot.Positive
public import OAI.NumberTheory.Langlands.Law.Pivot.Compact
public import OAI.NumberTheory.Langlands.Law.Pivot.Persist
public import OAI.NumberTheory.Langlands.Law.Stack
public import OAI.NumberTheory.Langlands.SeedTransport

/-!
# Simultaneous pivot optimization: descent

Assume the sum of PP lower bounds leads by >2d per pivot over the
maximum total field score c. After attaining this score with t,
we move the target legs by quotienting out cutouts. The lead is
preserved but c goes down by at least d. Impossible to repeat.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Pivot

open scoped Ac
variable [Serre.Available.{0}]
variable {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
variable {F G : AF C A} {ι : Type} [Fintype ι]

def Cap (v : ι → Pivot F G) (c : ℝ) :=
  ∀ p ∈ fieldSet F G, ∑ i, p (v i) ≤ c

theorem exists_peak (v : ι → Pivot F G) :
    ∃ p ∈ fieldSet F G, Cap v (∑ i, p (v i)) := by
  let f := fun p : Pivot F G → ℝ => ∑ i, p (v i)
  have g : Continuous f := continuous_finsetSum _ (fun _ _ => continuous_apply _)
  obtain ⟨p,h,k⟩ := (field_compact F G).exists_isMaxOn (field_nonempty ..) g.continuousOn
  exact ⟨p,h,fun _ z => k z⟩

variable [QLinear A] [AllLengths A]

structure Lead (v : ι → Pivot F G) (a : ι → ℝ) (c d : ℝ) : Prop where
  seed : HasSeed A
  low : ∀ i, (v i).Low (a i)
  cap : Cap v c
  gap : c < ∑ i, (a i - (d + d))

inductive Obstruction (c d : ℝ) : Prop
  | showLead {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
      [QLinear A] [AllLengths A] {ι : Type} [Fintype ι]
      {F G : AF C A} {v : ι → Pivot F G} {a}
      (h : Lead v a c d)

variable {v : ι → Pivot F G} {a : ι → ℝ} {c d : ℝ}

namespace Lead

omit [AllLengths A] in
theorem step (h : Lead v a c d) {I : Type} {U : UFrame I} {W : Step U A} (w : len _ W = 1) :
    Lead (fun i => (v i).map (via U W)) a c d where
  seed := h.seed.transport (via_scales w) zero_lt_one
  low i := (low_via w).mpr (h.low i)
  cap p hp := h.cap _ (holdsField_via w F G p hp)
  gap := h.gap

theorem after_two (h : Lead v a c d) (t s : AT F G)
    (win : ∑ i, points t (v i) = c)
    (i : ι) (hit : d ≤ (len A).sb ((v i).cutout t s)) :
    ∃ c' ≤ c - d, Obstruction c' d := by
  let S := fun j => (v j).cutout t s
  let b := fun j => (len A).sb (S j)
  have m : d ≤ ∑ j, b j :=
    hit.trans (Finset.single_le_sum (f := b) (fun _ _ => (len A).nonneg _) (Finset.mem_univ i))
  refine ⟨c - ∑ j, b j, sub_le_sub_left m _, .showLead
    (v := fun j => (v j).delete (S j)) (a := fun j => a j - b j)
    ⟨h.seed,fun j => Low.delete (h.low j) (S j),?_,?_⟩⟩
  · intro p hp
    have k : ∑ j, (1/2 : ℝ) * (points t (v j) + b j + p ((v j).delete (S j))) ≤ c :=
      h.cap _ (field_stack t s hp)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,win] at k
    linarith only [k]
  · have e := h.gap
    simp only [Finset.sum_sub_distrib] at *
    linarith only [e]

variable [Positive]

theorem after_one (pos : 0 < d) (h : Lead v a c d) (t : AT F G)
    (win : ∑ i, points t (v i) = c) :
    ∃ c' ≤ c - d, Obstruction c' d := by
  obtain ⟨i,miss⟩ : ∃ i, points t (v i) < a i - (d + d) := by
    by_contra! m
    exact h.gap.not_ge (win ▸ Finset.sum_le_sum (fun i _ => m i))
  let K := ((v i).block t).ker
  have f : d + d < a i - len A K.quot := by
    have e : points t (v i) = len A K.quot := (len A).rk_eq_quot_ker _
    linarith only [miss,e]
  obtain ⟨_,⟨I,U,W,s,w,rfl⟩,hit⟩ :=
    Positive.gain h.seed _ (Low.shrink (h.low i) K) pos f
  have j := via_scales w
  refine (h.step w).after_two (t.post _) s ?_ i ?_
  · simp only [points_seq j,one_mul,win]
  · rw [cutout_focus t j]
    exact hit

theorem reduce (pos : 0 < d) (h : Lead v a c d) :
    ∃ c' ≤ c - d, Obstruction c' d := by
  obtain ⟨p,r,k⟩ := exists_peak v
  have m := h.cap p r
  have l : Lead v a (∑ i, p (v i)) d := ⟨h.seed,h.low,k,m.trans_lt h.gap⟩
  obtain ⟨I,U,W,t,w,rfl⟩ := r
  obtain ⟨c',b,e⟩ := (l.step w).after_one pos t rfl
  exact ⟨c',b.trans (sub_le_sub_right m d),e⟩

end Lead

variable [Positive]

theorem Obstruction.impossible (pos : 0 < d) (h : Obstruction c d) : False := by
  obtain ⟨n,hn⟩ := exists_nat_gt (c/d)
  apply ((div_lt_iff₀ pos).mp hn).not_ge
  clear hn
  induction n generalizing c with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    obtain ⟨l⟩ := h
    exact le_trans (Finset.sum_nonneg (fun _ _ => (len _).nonneg _))
      (l.cap _ (field_now 0))
  | succ n ih =>
    obtain ⟨l⟩ := h
    obtain ⟨c',b,m⟩ := l.reduce pos
    rw [Nat.cast_succ,add_mul,one_mul]
    exact le_sub_iff_add_le.mp ((ih m).trans b)

open Filter Topology

theorem Cap.total (hc : Cap v c) (hs : HasSeed A) (low : ∀ i, (v i).Low (a i)) :
    ∑ i, a i ≤ c := by
  let f := fun d : ℝ => ∑ i, (a i - (d+d))
  have e : ∑ i, a i = f 0 := by simp [f]
  rw [e]
  have hf : Continuous f := by unfold f; fun_prop
  have t : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    hf.continuousAt.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact le_of_not_gt fun h =>
    Obstruction.impossible (c := c) (show 0 < d from hd) (.showLead ⟨hs,low,hc,h⟩)

theorem finite_opt (v : ι → Pivot F G) (hs : HasSeed A) :
    ∃ p ∈ fieldSet F G, ∀ i d, (v i).Low d → d ≤ p (v i) := by
  classical
  obtain ⟨p,r,k⟩ := exists_peak v
  refine ⟨p,r,fun i d hd => ?_⟩
  by_contra! m
  let a := fun j => if j = i then d else p (v j)
  have low (j) : (v j).Low (a j) := by
    unfold a
    split
    · subst j; exact hd
    · exact field_low r _
  apply (k.total hs low).not_gt
  apply Finset.sum_lt_sum
  · intro j _
    unfold a
    split
    · subst j; exact m.le
    · exact le_rfl
  · exact ⟨i,Finset.mem_univ _,by simpa only [a,ite_true]⟩

theorem optimize (hs : HasSeed A) (F G : AF C A) :
    ∃ p ∈ fieldSet F G, Elite p := by
  let t := fun v : Pivot F G => {p : Pivot F G → ℝ | ∀ d, v.Low d → d ≤ p v}
  have c (v) : IsClosed (t v) := by
    unfold t
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply v)
  obtain ⟨p,r,z⟩ := (field_compact F G).inter_iInter_nonempty t c (fun s => by
    obtain ⟨q,m,g⟩ := finite_opt (fun v : s => v.val) hs
    exact ⟨q,m,Set.mem_iInter₂.mpr (fun i hi => g ⟨i,hi⟩)⟩)
  exact ⟨p,r,fun v d => ⟨Low.mono (field_low r v),Set.mem_iInter.mp z v d⟩⟩

theorem proveAPI : API where
  attain := optimize

end OAI.NumberTheory.Langlands.Law.Pivot
