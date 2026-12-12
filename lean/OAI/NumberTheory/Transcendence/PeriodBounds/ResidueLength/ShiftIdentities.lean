module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ArithmeticShift
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.GeneratorRank
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.QuotientShift
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.BandSplitting
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.EntropyLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Center
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.LinearReadings

/-!
# Arithmetic recentering

Uses an exact recentering identity on quotient readings (see
`Current.Quotient`). Additional tiny ingredient: testing Upper
directly on a reading by common refinement. For the overall
recentering laws see also `HodgeBounds.thaw` (caps there [0,T]); here
we keep general depth.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Luster

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT

section

variable [Digit] {A : Arena} (G : Glow A)
  {X : Type} [Alphabet X] [AddCommGroup X] {t : ℝ}

private lemma up {Q : Type} [AddCommGroup Q] (π : X → Q)
    (h : ∀ x y, π (x+y) = π x + π y) (ht : 0 ≤ t) :
    Upper t (A.read π t) := by
  -- For economy: via a generalization from WireProof (now upstream).
  intro Y _ f
  simpa [CuspComparison.reread] using DigitWindows.upper_reading (A := A) ht π h f

omit [AddCommGroup X] in
private lemma readProduct {Q K : Type} [Alphabet Q] [Alphabet K]
    (e : X ≃ Q × K) (ht : 0 ≤ t) :
    A.read (fun x => (e x).1) t = run e.symm (A.anchor Q t ⊠ A.anchor K 0) := by
  have p : A.read Prod.fst t = A.anchor Q t ⊠ A.anchor K 0 := A.ray_fst ⟨t,ht⟩
  rw [← p]
  exact (A.run_read e.symm Prod.fst ht).symm

variable [Arena.Facts]

omit [Alphabet X] in
private lemma atZero {J T : ℝ} {x : A X} (h : Caps (-J) T x) :
    Caps 0 (T+J) (A.shift x J) :=
  neg_add_cancel J ▸ h.shift J

private theorem report (J T : ℝ) : Report G J T X where
  isometric hx hy := (G.dist_record (atZero hx) (atZero hy)).trans (A.dist_shift_shift ..)
  geo hx hy t := by
    rw [atDepth, (A.isometry_shift J).map_chord]
    exact G.record_chord (atZero hx) (atZero hy) t
  tensor hx hy := by
    rw [atDepth, A.shift_pack]
    exact G.record_pack (atZero hx) (atZero hy)
  toTile ht := by
    rw [atDepth, A.shift_anchor]
    exact G.record_anchor X (by linarith)
  intertwine e _ hx := by
    rw [atDepth, atDepth, ← A.run_shift]
    exact (G.record_run (atZero hx) e).symm
  disk f hf := by
    have key (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) 1) : Caps (-J) T (fill f z) := by
      rcases disk_cases hz with h|⟨w,rfl⟩
      · rw [fill_eq h]
        exact caps_wCenter _ fun _ => hf _
      · rw [fill_circle]; exact hf _
    have holo : WHolo (fun z => atDepth G J (fill f z)) (Metric.closedBall 0 1) :=
      G.wholo_record ((wholo_fill f).map (A.wMap_shift J)) fun _ hz => atZero (key _ hz)
    let g : C(Circle, G X) :=
      ⟨_, holo.continuousOn.comp_continuous continuous_subtype_val (fun _ => by simp)⟩
    refine ⟨g, fun z => ?_, fun z hz => ⟨key z hz, holo.eq_fill g (fun _ => rfl) hz⟩⟩
    rw [← fill_circle]; rfl
  operand {Q K} _ _ _ _ e h hJ _ ht := by
    dsimp only
    refine ⟨⟨ht,A.lower_read _ ht,up _ h ht⟩, ?_⟩
    rw [readProduct _ ht, show e.symm = (invG e : Q × K ⇝ X) from rfl, run_inv']
    refine ⟨(A.caps_anchor ht le_rfl).pack (A.caps_anchor le_rfl ht), rfl, ?_⟩
    rw [atDepth, ← A.run_shift, A.shift_pack, A.shift_anchor, A.shift_anchor, zero_add]
    exact G.record_bilevel e h hJ (by linarith)
  test e h hJ _ ht _ hx := by
    rw [readProduct _ ht]
    exact G.dist_record_read e h hJ ht hx

end

section
open scoped Alphabet

variable [Digit] {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
  (D : CyclicCoordinates Q)

private lemma tiny (i : D.Ix) (h : ¬1 ≤ D.n i) (x : DigitRing (D.n i)) : x.val = 0 := by
  have t := ZMod.val_lt x
  have : Digit.val ^ D.n i = 1 := by rw [show D.n i = 0 by omega, pow_zero]
  omega

private noncomputable def active : CyclicCoordinates Q where
  Ix := {i // 1 ≤ D.n i}
  n i := D.n i.val
  roll := D.roll.trans
    { toFun := fun x i => x i.val
      invFun := fun y i => if h : 1 ≤ D.n i then y ⟨i,h⟩ else 0
      left_inv := fun x => funext fun i => by
        dsimp
        split
        · rfl
        · rename_i h
          apply ZMod.val_injective
          rw [ZMod.val_zero, tiny D i h]
      right_inv := fun y => funext fun i => dite_eq_left i.property
      map_add' := fun _ _ => rfl }

private lemma activeSum (u : D.Ix → X) (q : Q) :
    D.sumUp u q = (active D).sumUp (fun i => u i.val) q := by
  unfold CyclicCoordinates.sumUp
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 1 ≤ D.n i)]
  have z : (∑ i : {i // ¬1 ≤ D.n i}, (D.roll q i.val).val • u i.val) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [tiny D i.val i.property, zero_smul]
  rw [z, add_zero]
  rfl

private lemma quota [Alphabet X] [Alphabet Q] [Alphabet K]
    {e : X ≃ Q × K} (h : GoodChart e) : Quota e where
  -- first two as rank_quot, rank_ker (PeriodBounds.DiagramBounds.Diagram)
  quotient := AddGroup.rank_le_of_surjective _ h.surjective
  kernel := CyclicCoordinates.rank_le _ h.injective
  positive := by
    obtain ⟨d,_⟩ := CyclicCoordinates.exists_opt Q
    exact ⟨active d, fun i => i.property⟩
  size := CyclicCoordinates.size_eq_rank
  trim d u hu :=
    ⟨active d, _, fun q => (hu q).trans (activeSum d u q), fun i => i.property⟩

end

open Filter in
private lemma fades [ResidueTerms.Claims] : UniformShiftLimit := by
  intro U n ε he
  obtain ⟨r,h⟩ := ResidueTerms.Claims.small he U n
  have tends := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  filter_upwards [tends.eventually (eventually_ge_atTop r),
    tends.eventually (eventually_gt_atTop 0)] with k hk hk'
  intro _ _ G _ _ _ _ _ _ _ _ _ _ hn e g D u hu x hx hy
  have q := quota g
  obtain ⟨d,v,p,b⟩ := q.trim D u hu
  have m := ((q.size d b).le.trans q.quotient).trans hn
  exact (div_le_iff₀ hk').mpr
    ((ResidueTerms.Claims.change_law G g d n m p hx hy).trans (h _ hk))

public theorem Claims.of_prerequisites [Arena.Facts] [CyclicCoordinates.Claims] [ResidueTerms.Claims] : Claims := by
  refine ⟨inferInstance, inferInstance, inferInstance, fades, ?_, ?_, ?_, ?_⟩
  · intros
    exact report ..
  · intros
    apply quota; assumption
  · intros _ _ _ _ _ _ _ p
    exact ⟨p.good, p.rolls⟩
  intro _ e
  have : Fact (1 < Digit.val ^ 1) := ⟨by simpa using Digit.prime.one_lt⟩
  refine ⟨DigitRing.goodChart _ _ _, ?_, one_ne_zero⟩
  have h : (-1:DigitRing 1).val + (1:DigitRing 1).val = Digit.val ^ 1 := by
    have := DigitRing.val_carry (-1:DigitRing 1) 1
    rw [neg_add_cancel, ZMod.val_zero] at this
    rw [ZMod.val_one] at this ⊢
    omega
  apply e.symm.injective
  rw [Equiv.symm_apply_apply]
  let f (x y : DigitRing 1) : DigitRing 2 := ((x.val + Digit.val^1*y.val : ℕ) : DigitRing 2)
  change f (-1) 0 + f 1 0 = f 0 1
  rw [ZMod.val_one] at h
  simp only [f, ZMod.val_zero, mul_zero, add_zero, zero_add, ← Nat.cast_add, h, ZMod.val_one,
    mul_one]

end OAI.NumberTheory.Transcendence.PeriodBounds.Luster
