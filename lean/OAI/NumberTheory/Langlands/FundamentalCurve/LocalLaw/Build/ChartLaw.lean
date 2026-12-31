module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Readout
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FlatChart
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Edges
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.SameCalls

/-!
# Obtaining a chart from stable operators or prescribed joint laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build


variable {L X Y K : Type} [Lattice L] [Ranked L] [Window L]
variable [TopologicalSpace X] [TopologicalSpace Y] {m : Mean X} {n : Mean Y}

variable {o : L} {F : K → Clip L} {s : K → X → ℝ} {t : K → Y → ℝ}

theorem Recorded.same (h : Recorded o F m s) (k : Recorded o F n t) : SameCalls m n s t := by
  intro I _ p c
  let l := Finset.univ.toList.map p
  have a (x) : (l.map s).sum x = ∑ i, s (p i) x := by
    simp [l, Function.comp_def]
  have b (y) : (l.map t).sum y = ∑ i, t (p i) y := by
    simp [l, Function.comp_def]
  simp_rw [← a, ← b, ← h.pay, ← k.pay]


/-- Change of sample. -/
theorem reads_transfer [CompactSpace X] [CompactSpace Y]
    (h : SameCalls m n s t) (ct : ∀ i, Continuous (t i)) (hn : n.Full)
    {C : Chart o m} (r : ∀ i, Reads C (F i) (s i)) :
    ∃ D : Chart o n, ∀ i, Reads D (F i) (t i) := by
  let D : Chart o n := {
    reads := fun z v => Continuous v ∧ ∃ u, C.reads z u ∧ ∀ x y, (∀ i, s i x = t i y) → u x = v y
    full := hn
    base := ⟨continuous_const, _, C.base, fun _ _ _ => rfl⟩
    continuous := fun _ _ k => k.1
    rk_eq := by
      rintro _ _ ⟨-,u,hu,e⟩
      exact (C.rk_eq hu).trans (h.upgrade (fun i => (r i).continuous) ct C.full hn
        (C.continuous hu) e)
    shift := by
      rintro _ _ ⟨c,_,hu,e⟩ a
      exact ⟨c.add continuous_const, _, C.shift hu a, fun x y k => by rw [e x y k]⟩
    sup := by
      rintro _ _ _ _ ⟨c,_,hu,e⟩ ⟨d,_,hv,f⟩
      exact ⟨c.max d, _, C.sup hu hv, fun x y k => congrArg₂ max (e x y k) (f x y k)⟩
    inf := by
      rintro _ _ _ _ ⟨c,_,hu,e⟩ ⟨d,_,hv,f⟩
      exact ⟨c.min d, _, C.inf hu hv, fun x y k => congrArg₂ min (e x y k) (f x y k)⟩ }

  refine ⟨D, fun i => ⟨(r i).tight, ?_, ?_⟩⟩
  · rintro _ _ ⟨c,_,hu,e⟩
    refine ⟨c.add (ct i).neg, _, (r i).moves.forward hu, fun x y k => ?_⟩
    simp [e x y k, k]
  · rintro _ _ ⟨c,_,hu,e⟩
    refine ⟨c.sub (ct i).neg, _, (r i).moves.backward hu, fun x y k => ?_⟩
    simp [e x y k, k]

/-- Calibration at a base point. -/
structure Calibrated (o : L) (A : Clip L) : Prop where
  tight : A.Tight
  scale (c : ℝ) (n : ℕ) : (A^n).pay o (n*c) = n * A.pay o c

variable {A : Clip L}

private theorem motion (h : A.Tight) : Motion A.action :=
  ⟨h.models.gap_map, h.models.roll_map⟩

private theorem stable (h : Calibrated o A) (c : ℝ) : Stable (roll c * A.action) o := by
  intro n
  have pow : (A^n).Models (A.action^n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; exact .one
    | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h.tight.models
  have r : (roll c : L ≃o L)^n = roll (n*c) := by
    clear pow
    induction n with
    | zero =>
      simp only [pow_zero,Nat.cast_zero,zero_mul]
      ext x
      exact (roll_zero x).symm
    | succ n ih =>
      rw [pow_succ,ih,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      ext x
      exact roll_roll ..

  rw [((motion h.tight).commute_roll c).symm.mul_pow, r,
    RelIso.mul_apply, RelIso.mul_apply, ← pow.pay, ← h.tight.models.pay, h.scale]

/-- Simultaneous chart. -/
theorem chart (h : ∀ i, Calibrated o (F i)) (comm : ∀ i j, Commute (F i) (F j)) :
    ∃ (E : Ensemble) (C : Chart o E.mean) (s : K → E.space → ℝ),
      ∀ i, Reads C (F i) (s i) := by
  have c (i j) : Commute (F i).action (F j).action := by
    unfold Commute SemiconjBy
    rw [← (h i).tight.action_mul (h j).tight, (comm i j).eq, (h j).tight.action_mul (h i).tight]
  obtain ⟨E,C,r⟩ := flat_chart o _ (fun i => motion (h i).tight) c (fun i => stable (h i))
  choose s hs using r
  exact ⟨E, C, fun i => -s i, fun i => ⟨(h i).tight, by simpa using hs i⟩⟩

theorem Recorded.calibrated [CompactSpace X]
    (h : Recorded o F m s) (i : K) (hs : (F i).Stationary) :
    Calibrated o (F i) := by
  have p (a : ℝ) : (F i).pay o a = m.expect (fun x => max (a - s i x) 0) := by
    simpa using h.pay [i] a
  constructor
  · obtain ⟨a,ha⟩ := (isCompact_range (h.continuous i)).bddAbove
    have k (b) (hb : a ≤ b) : (F i).fee o b = m.expect (s i) := by
      have e (x) : max (b - s i x) 0 = b - s i x :=

        max_eq_left (sub_nonneg.mpr ((ha (Set.mem_range_self x)).trans hb))
      have q := p b
      simp_rw [e] at q
      rw [Clip.pay_eq, Mean.expect_sub, Mean.expect_const] at q
      linarith only [q]
    apply hs.tight (o := o) (a := a)
    exact fun b hb => (k b hb).trans (k a le_rfl).symm
  · intro c n
    have q := h.pay (List.replicate n i) (n*c)
    simp only [List.map_replicate,List.prod_replicate,List.sum_replicate] at q
    rw [q, p, ← Mean.expect_const_mul]
    apply m.congr
    intro x
    rw [Pi.smul_apply,nsmul_eq_mul,mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_sub, mul_zero]

/-- Reconstruct a simultaneous chart from recorded pay laws. -/
theorem Recorded.chart [CompactSpace X] (h : Recorded o F m s) (hm : m.Full)
    (hs : ∀ i, (F i).Stationary) (comm : ∀ i j, Commute (F i) (F j)) :
    ∃ C : Chart o m, ∀ i, Reads C (F i) (s i) := by
  obtain ⟨_,_,_,r⟩ := Build.chart (fun i => h.calibrated i (hs i)) comm
  exact reads_transfer ((recorded r).same h) h.continuous hm r

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

