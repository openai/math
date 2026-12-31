module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.OrbitLaw

/-! Cutting into cells. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

open Tower.Level

structure Seats {ι : Type} (V : ι → Set L.Pt) : Prop where
  cell (i) : Cell (V i)
  disjoint : Pairwise (Function.onFun Disjoint V)
  sum : eta L = Measure.sum (fun i => (eta L).restrict (V i))

variable [Grid L]

private lemma on_track (x : L.Pt) :
    ∃ (ι : Type) (V : ι → Set L.Pt) (_ : Countable ι),
      (∀ i, Cell (V i)) ∧ (∀ i, V i ⊆ track x) ∧
      Pairwise (Function.onFun Disjoint V) ∧
      (∀ᵐ y ∂orbitLaw x, y ∈ ⋃ i, V i) := by
  by_cases k : IsCompact (track x)
  · refine ⟨Unit,fun _ => track x,inferInstance,fun _ => .compact ⟨x,k⟩,
      fun _ => Subset.rfl,fun _ _ h => (h (Subsingleton.elim ..)).elim,?_⟩
    simpa using orbitLaw_ae x
  have h : Away x := k
  let a (i : ℤ) : ℝ := i / 200
  let V (i : ℤ) := strip x (a i) (a (i+1))
  have c (i) : Cell (V i) := .strip h (by
    dsimp [SmallPair,a]
    push_cast
    constructor <;> linarith)
  refine ⟨ℤ,V,inferInstance,c,fun _ => strip_track,?_,?_⟩
  · have d (i j : ℤ) (e : i < j) : Disjoint (V i) (V j) := by
      rw [disjoint_left]
      rintro _ ⟨z,hz,rfl⟩ g
      have q : a (i+1) ≤ a j :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show i+1 ≤ j by omega)) (by norm_num)
      exact hz.2.not_ge (q.trans ((h.mem _).mp g).1.le)
    intro i j n
    rcases lt_or_gt_of_ne n with e|e
    · exact d i j e
    · exact (d j i e).symm
  · rw [h.orbitLaw_eq, ae_map_iff (p := fun y => y ∈ ⋃ i, V i) (roam x).aemeasurable
      (MeasurableSet.iUnion (fun i => (c i).measurable))]
    have g : ∀ᵐ t ∂volume, ∃ i, t ∈ Ioo (a i) (a (i+1)) := by
      have e : ∀ᵐ t ∂volume, t ∉ range a := by
        simpa only [ae_iff,not_not,ofPred_mem_eq] using ((countable_range a).measure_zero volume)
      filter_upwards [e] with t ht
      refine ⟨⌊t*200⌋,lt_of_le_of_ne ?_ (fun k => ht ⟨_,k⟩),?_⟩
      · exact (div_le_iff₀ (by norm_num)).mpr (Int.floor_le _)
      · unfold a; push_cast; linarith [Int.lt_floor_add_one (t*200)]
    filter_upwards [(kappa_time L).quasiMeasurePreserving.ae g]
    rintro z ⟨i,hi⟩
    exact mem_iUnion.mpr ⟨i,z,hi,rfl⟩

lemma seats (L : T.Level) [Grid L] : ∃ (ι : Type) (V : ι → Set L.Pt), Seats V := by
  choose I V count cell sub d cover using fun i : Car L => on_track (start i)
  have eq (i) : orbitLaw (start i) = Measure.sum (fun k => (eta L).restrict (V i k)) := by
    have : Countable (I i) := count i
    rw [← Measure.restrict_iUnion (d i) (fun k => (cell i k).measurable),
      ← Measure.restrict_restrict_of_subset (iUnion_subset (sub i)),
      eta_on_track,Measure.restrict_eq_self_of_ae_mem (cover i)]
  refine ⟨Sigma I,fun p => V p.1 p.2,fun _ => cell _ _,?_,?_⟩
  · rintro ⟨i,k⟩ ⟨j,l⟩ n
    change Disjoint (V i k) (V j l)
    rw [disjoint_left]
    intro x hx hy
    have e := track_eq ⟨x,sub i k hx,sub j l hy⟩
    rw [track_start,track_start] at e
    obtain rfl : i = j := Subtype.ext e
    exact disjoint_left.mp (d i (fun h => n (congrArg (Sigma.mk i) h)) : Disjoint _ _) hx hy
  ext S h
  rw [eta_apply h,Measure.sum_apply _ h]
  simp_rw [eq,Measure.sum_apply _ h]
  exact (ENNReal.tsum_sigma _).symm
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
