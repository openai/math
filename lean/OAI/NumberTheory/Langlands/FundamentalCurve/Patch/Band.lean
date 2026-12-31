module

public import OAI.NumberTheory.Langlands.Profile.OpenStep
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.ShadowBasic

/-!
# Profiles on bands

Auxiliary construction of profiles on short time intervals, with
controlled covers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Patch

open Langlands

open _root_.MeasureTheory Set Langlands.Profile Langlands.TimeGroup

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]

structure Box (A : Profile G) (c r h : ℝ) : Prop where
  supp : ∀ x ∈ tsupport A, |x.1.toAdd - c| ≤ r
  le (x) : A x ≤ h

structure Band (A : Profile G) (c l r h : ℝ) : Prop extends Box A c r h where
  step : ∀ [DiscreteTopology G] [BorelSpace G] [Group G] [Subsingleton G], A.OpenStep
  top (x) : |x.1.toAdd - c| ≤ l → A x = h

variable (G)

private def strip (c r : ℝ) : Set (TimeGroup G) :=
  (fun x => x.1.toAdd) ⁻¹' Metric.closedBall c r

omit [TopologicalSpace G] [MeasurableSpace G] in
private lemma mem_strip (c r x) : x ∈ strip G c r ↔ |x.1.toAdd - c| ≤ r := by
  simp [strip, Real.dist_eq]

omit [MeasurableSpace G] in
private lemma compact [CompactSpace G] (c r) : IsCompact (strip G c r) :=
  isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall ..)

omit [MeasurableSpace G] in
private lemma closed (c r) : IsClosed (strip G c r) :=
  Metric.isClosed_closedBall.preimage continuous_fst.toAdd

section
variable [CompactSpace G] [BorelSpace G]

private lemma strip_mass [Group G] [IsTopologicalGroup G] (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (kappa G).real (strip G c r) = 2 * r := by
  have h : MeasurePreserving (fun x => x.1.toAdd) (kappa G) volume :=
    preserving_toAdd.comp measurePreserving_fst
  rw [strip, h.measureReal_preimage measurableSet_closedBall.nullMeasurableSet,
    Measure.real, Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]

theorem exists_band (c l r h : ℝ) (hl' : l < r ∧ 0 < r) (hp : 0 < h) :
    ∃ A : Profile G, Band A c l r h := by
  have hh := hp.le
  obtain ⟨hl,hr⟩ := hl'
  let u := (fun x : TimeGroup G => x.1.toAdd) ⁻¹' Ioo (c-r) (c+r)
  have hu : IsOpen u := isOpen_Ioo.preimage continuous_fst.toAdd
  have hs : closure u ⊆ strip G c r := by
    apply closure_minimal _ (closed ..)
    rintro x ⟨h1,h2⟩
    exact (mem_strip ..).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
  let A := Profile.strip hu.measurableSet
    ((compact ..).of_isClosed_subset isClosed_closure hs) h.toNNReal
  have e : A.toFun = u.indicator (fun _ => h) := by
    change u.indicator (fun _ => max h 0) = _
    rw [max_eq_left hh]
  refine ⟨A, ⟨⟨fun x hx => ?_, fun x => ?_⟩, ?_, fun x hx => ?_⟩⟩
  · refine (mem_strip ..).mp (hs ?_)
    rw [tsupport, e] at hx
    exact closure_mono (support_indicator_subset ..) hx
  · rw [e, indicator]
    split
    · exact le_rfl
    · exact hh
  · intro _ _ _ _
    have hu' : legSet (c-r) (c+r) (1 : G) = u :=
      Set.ext (fun x => and_iff_left (show x.2 = 1 from Subsingleton.elim ..))
    have eq : A = openLeg (c-r) (c+r) (1 : G) h := by
      ext
      rw [e, coe_openLeg, hu', max_eq_left hh]
    rw [eq]
    exact .leg (by linarith) hp
  · rw [e, indicator_of_mem]
    rw [abs_le] at hx
    exact ⟨by linarith, by linarith⟩

variable {G} {A : Profile G} {c l r h : ℝ}

variable [Group G] [IsTopologicalGroup G]

lemma Box.mass_le (b : Box A c r h) (hr : 0 ≤ r) :
    A.mass ≤ 2 * r * h := by
  calc
    _ = ∫ x in strip G c r, A x ∂kappa G :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun he =>
          hx ((mem_strip ..).mpr (b.supp _ he))))).symm
    _ ≤ ∫ _ in strip G c r, h ∂kappa G :=
      integral_mono A.integrable.integrableOn
        (integrableOn_const (compact ..).measure_lt_top.ne) b.le
    _ = _ := by rw [setIntegral_const, strip_mass _ _ hr, smul_eq_mul]

lemma Band.le_mass (b : Band A c l r h) (hl : 0 ≤ l) :
    2 * l * h ≤ A.mass := by
  calc
    _ = ∫ _ in strip G c l, h ∂kappa G := by
      rw [setIntegral_const, strip_mass _ _ hl, smul_eq_mul]
    _ = ∫ x in strip G c l, A x ∂kappa G :=
      setIntegral_congr_fun (closed ..).measurableSet
        (fun x hx => (b.top x ((mem_strip ..).mp hx)).symm)
    _ ≤ _ := setIntegral_le_integral A.integrable (Filter.Eventually.of_forall A.nonneg)

end

variable {G} {A B : Profile G} {c r h d s i : ℝ}

lemma Box.disjoint (a : Box A c r h) (b : Box B d s i)
    (hle : c+r < d-s) : Disjoint (tsupport A) (tsupport B) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  linarith [(abs_le.mp (a.supp x hx)).2, (abs_le.mp (b.supp x hy)).1]

lemma Box.add (a : Box A c r h) (b : Box B c r h)
    (hd : Disjoint (tsupport A) (tsupport B)) : Box (A+B) c r h where
  supp x hx := (tsupport_add A B hx).elim (a.supp x) (b.supp x)
  le x := by
    rw [Profile.add_apply]
    by_cases hx : x ∈ tsupport A
    · rw [image_eq_zero_of_notMem_tsupport (disjoint_left.mp hd hx), add_zero]
      exact a.le x
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_add]; exact b.le x

lemma Box.mono (a : Box A c r h) (h' : |c-d|+r ≤ s) (hi : h ≤ i) : Box A d s i where
  supp x hx := by
    have h1 := abs_le.mp (a.supp x hx)
    exact abs_le.mpr ⟨by linarith [neg_le_abs (c-d)], by linarith [le_abs_self (c-d)]⟩
  le x := (a.le x).trans hi

lemma Box.shadow (a : Box A c r h) {p} (hp : p ∈ A.shadow) :
    |p.1.1.toAdd - c| ≤ r ∧ p.2 ≤ h := by
  refine ⟨a.supp _ (A.fst_shadow hp), ?_⟩
  have hs : A.subgraph ⊆ {q | q.2 ≤ h} := fun q hq => hq.2.2.trans (a.le _)
  exact closure_minimal hs (isClosed_le continuous_snd continuous_const) hp

lemma Band.covers [Group G] {C : Profile G} {l w k : ℝ}
    (u : Band C (c+d) l w k) (a : Box A c r h) (b : Box B d s i)
    (hl : r+s ≤ l) (hi : i < (k-h)*Real.exp (c-r)) :
    C.Covers (grow A.shadow B.shadow) := by
  rw [covers_grow]
  intro p hp q hq
  obtain ⟨hap, hph⟩ := a.shadow hp
  obtain ⟨hbq, hqi⟩ := b.shadow hq
  rw [abs_le] at hap hbq
  rw [u.top]
  · have hn := (B.nonneg 1).trans (b.le _)
    have hkh : 0 < k-h :=
      pos_of_mul_pos_left (hn.trans_lt hi) (Real.exp_pos _).le
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ (scale_pos _)]
    exact hqi.trans_lt (hi.trans_le (mul_le_mul (by linarith)
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by linarith)))
  · rw [Prod.fst_mul, toAdd_mul, abs_le]; constructor <;> linarith

lemma Box.adjoint [Group G] [IsTopologicalGroup G] [BorelSpace G]
    (a : Box A c r h) (hi : Real.exp (c+r) * h ≤ i) :
    Box A.adjoint (-c) r i where
  supp := by
    intro x hx
    suffices x⁻¹ ∈ tsupport A by
      have he := a.supp _ this
      rw [Prod.fst_inv, toAdd_inv, abs_le] at he
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    by_contra hn
    have hc : IsClosed {x : TimeGroup G | x⁻¹ ∈ tsupport A} :=
      (isClosed_tsupport _).preimage continuous_inv
    apply hn
    refine closure_minimal ?_ hc hx
    intro z hz
    by_contra he
    exact hz (by rw [Profile.adjoint_apply, image_eq_zero_of_notMem_tsupport he, mul_zero])
  le x := by
    rw [Profile.adjoint_apply]
    apply le_trans _ hi
    by_cases hx : x⁻¹ ∈ tsupport A
    · have he := abs_le.mp (a.supp _ hx)
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (a.le _) (A.nonneg _) (Real.exp_pos _).le
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le ((A.nonneg x).trans (a.le _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Patch
