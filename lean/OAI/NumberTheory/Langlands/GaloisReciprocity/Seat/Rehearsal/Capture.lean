module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Cancel
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.ArcOps
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Capturing a shadow

Given a bounded profile F and the orbital shadow of a set U in an arc,
one high constant profile on U dominates the shadow-piece of F in
specialization. This works at every evaluation simultaneously.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Rehearsal

open ArithmeticIntersections Set

variable {R : Arith} {K : Sky} {S : Seat R K} {P : S.Peeler} {p : Nat.Primes}
variable (h : S.Rehearsal P p) (C : R.Bundle) (a b : ℝ)
variable {U : Set K.Z} (hm : MeasurableSet U) (lo hi : ℝ)
variable (hl : hi - lo < logPrime p) (hb : ∀ z ∈ U, z.1.toAdd ∈ Icc lo hi)

include h hm hl hb

private lemma capture_one (m : ℝ) (j : ℤ) :
    ∃ G : Profile K.G, (∀ z, z ∉ U → G z = 0) ∧
      ∀ e (F : Profile K.G), (∀ z, F z ≤ m) →
        (∀ z, F z ≠ 0 → S.hop p j e z ∈ U) →
        S.Subframe C p a b e F G := by
  have hu : IsCompact (closure U) := by
    have hic : IsCompact (Multiplicative.toAdd ⁻¹' Icc lo hi) :=
      (isCompact_Icc : IsCompact (Icc lo hi))
    exact (hic.prod isCompact_univ).closure_of_subset fun z hz => ⟨hb z hz,trivial⟩
  let r := rate p (-j) lo
  let M := max m (m + max 0 (b-a)/r)
  let G := Profile.strip hm hu M.toNNReal
  have next (z) (hz : z ∉ U) : G z = 0 := by simp [G,hz]
  have big (z) (hz : z ∈ U) : M ≤ G z := by simp [G,hz]
  refine ⟨G, next, fun e F bd mem => ?_⟩
  by_cases hj : j = 0
  · apply h.subframe_mono
    refine .of_forall fun z => ?_
    by_cases hz : F z = 0
    · rw [hz]; exact G.nonneg z
    · exact (bd z).trans ((le_max_left ..).trans (big _ (by simpa [hj] using mem z hz)))
  apply h.subframe_cross (j := j)
  · rw [← neg_neg j]
    apply Twin.flip
    refine ⟨neg_ne_zero.mpr hj, lo, hi, hl, .of_forall fun z hz =>
      hb z (by_contradiction fun k => hz (next z k)), .of_forall fun z hz => ?_⟩
    have hz' := hb _ (mem z hz)
    rw [hop_time] at hz'
    rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact ⟨sub_le_iff_le_add.mpr hz'.1, le_sub_iff_add_le.mpr hz'.2⟩
  · refine .of_forall fun z hz => ?_
    have hr : 0 < r := rate_pos ..
    refine (le_max_right 0 _).trans ?_
    calc
      max 0 (b-a) = max 0 (b-a)/r * r := (div_mul_cancel₀ _ hr.ne').symm
      _ ≤ (G (S.hop p j e z)-F z) * rate p j z.1.toAdd := by
        apply mul_le_mul_of_nonneg
        · rw [le_sub_iff_add_le']
          exact (add_le_add (bd z) le_rfl).trans ((le_max_right ..).trans (big _ (mem z hz)))
        · have hz' := (hb _ (mem z hz)).1
          rw [hop_time] at hz'
          rw [← rate_flip]
          unfold r rate
          have := logPrime_pos p
          gcongr
        · exact div_nonneg (le_max_left ..) hr.le
        · exact (rate_pos ..).le

variable [Arith.EvalRank]

omit h hm hl hb [Arith.EvalRank] in
private lemma bd {m : ℝ} {F : Profile K.G} (bd : ∀ z, F z ≤ m)
    {s : Set K.Z} (hs : MeasurableSet s) (z) : F.restrict hs z ≤ m := by
  rw [Profile.coe_restrict]
  by_cases hz : z ∈ s
  · rw [indicator_of_mem hz]; exact bd z
  · rw [indicator_of_notMem hz]; exact (F.nonneg z).trans (bd z)

private lemma capture_many (m : ℝ) (J : Finset ℤ) :
    ∃ G : Profile K.G, (∀ z, z ∉ U → G z = 0) ∧
      ∀ e (F : Profile K.G), (∀ z, F z ≤ m) →
        (∀ z, F z ≠ 0 → ∃ j ∈ J, S.hop p j e z ∈ U) →
        S.Subframe C p a b e F G := by
  induction J using Finset.induction with
  | empty =>
    refine ⟨0, fun _ _ => rfl, fun e F _ mem => h.subframe_mono (.of_forall fun z => ?_)⟩
    by_contra! hn
    obtain ⟨j,hj,_⟩ := mem z hn.ne'
    exact Finset.notMem_empty j hj
  | insert j J _ ih =>
    obtain ⟨G,hg,g⟩ := ih
    obtain ⟨T,ht,t⟩ := h.capture_one C a b hm lo hi hl hb m j
    refine ⟨T+G, fun z hz => by simp [hg z hz,ht z hz], fun e F hf mem => ?_⟩
    let s := S.hop p j e ⁻¹' U
    have hs : MeasurableSet s := hm.preimage (S.continuous_hop p j e).measurable
    have split : F.restrict hs + F.restrict hs.compl = F := by
      ext z
      by_cases hz : z ∈ s <;> simp [hz]
    rw [← split]
    refine h.subframe_add_add (t e _ (bd hf _) ?_) (g e _ (bd hf _) ?_)
    · intro z hz
      change z ∈ s
      exact by_contradiction fun k => hz (by simp [k])
    · intro z hz
      by_cases k : z ∈ s
      · exact (hz (by simp [k])).elim
      · obtain ⟨i,hi,hi'⟩ := mem z (by simpa [k] using hz)
        exact ⟨i,(Finset.mem_insert.mp hi).resolve_left (by rintro rfl; exact k hi'),hi'⟩

public lemma capture (F : Profile K.G) :
    ∃ G : Profile K.G, (∀ z, z ∉ U → G z = 0) ∧
      ∀ e (he : MeasurableSet (S.shadow p U e)), S.Subframe C p a b e (F.restrict he) G := by
  obtain ⟨m,mass⟩ := F.isSignal.bdd
  have c : Continuous (fun z : K.Z => z.1.toAdd) := by fun_prop
  obtain ⟨l,hl'⟩ := F.hasCompactSupport.bddBelow_image c.continuousOn
  obtain ⟨r,hr'⟩ := F.hasCompactSupport.bddAbove_image c.continuousOn
  let J := Finset.Icc ⌊(lo-r) / logPrime p⌋ ⌈(hi-l) / logPrime p⌉
  obtain ⟨G,hg,g⟩ := h.capture_many C a b hm lo hi hl hb m J
  refine ⟨G,hg,fun e he => g e _ (bd (fun z => (le_abs_self _).trans (mass z)) he) ?_⟩
  intro z hz
  rw [Profile.coe_restrict] at hz
  have kz : z ∈ S.shadow p U e := by_contradiction fun k => hz (indicator_of_notMem k _)
  rw [indicator_of_mem kz] at hz
  obtain ⟨j,hj⟩ := kz
  have t := hb _ hj
  rw [hop_time] at t
  have L : l ≤ z.1.toAdd := hl' ⟨z,subset_tsupport _ hz,rfl⟩
  have R' : z.1.toAdd ≤ r := hr' ⟨z,subset_tsupport _ hz,rfl⟩
  refine ⟨j,Finset.mem_Icc.mpr ⟨?_,?_⟩,hj⟩
  · exact Int.cast_le.mp ((Int.floor_le _).trans ((div_le_iff₀ (logPrime_pos p)).mpr
      (by linarith only [R',t.1])))
  · exact Int.cast_le.mp (le_trans ((le_div_iff₀ (logPrime_pos p)).mpr
      (by linarith only [L,t.2])) (Int.le_ceil _))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Rehearsal
