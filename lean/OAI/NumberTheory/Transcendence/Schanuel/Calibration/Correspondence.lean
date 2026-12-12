module

public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Record
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.DiskCriterion
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Realization
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# The correspondence theorem

Given a detecting ClosedPairs, obtain a séance along any transmission relay.
Use recentring to seed the boundary correspondence: it suffices to admissiblePair
the genuine positive data, after recentring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Calibration

/-! ## Two hatching rules -/

namespace Pairing

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f}
  {X Y : Rack}

lemma PairClass.admissiblePair_perm_iff (H : PairClass f w E) (e : Perm X Y) (x : Family f E X) :
    H.admissiblePair Y (x.perm e) ↔ H.admissiblePair X x := by
  let e' : Perm Y X := fun n b => (e n b).symm
  have eq : (x.perm e).perm e' = x := by
    funext i s θ
    exact run_inv (e.act f i s θ) (x i s θ)
  exact ⟨fun h => eq ▸ H.perm e' h, H.perm e⟩

lemma ClosedPairs.admissiblePair_pack_iff (H : ClosedPairs f w E) (x : Family f E X) (y : Family f E Y) :
    H.admissiblePair (X.prod Y) (x.pack y) ↔ H.admissiblePair X x ∧ H.admissiblePair Y y := by
  refine ⟨fun h => ⟨H.fst h, ?_⟩, fun h => H.pack h.1 h.2⟩
  let e : Perm (X.prod Y) (Y.prod X) := fun _ _ => .prodComm _ _
  have eq : (x.pack y).perm e = y.pack x := by
    funext i s θ
    exact run_swap (x i s θ) (y i s θ)
  have h' := H.perm e h
  rw [eq] at h'
  exact H.fst h'

end Pairing

namespace Calibration

open Pairing DiskDiagram

section

variable {p : Plan} [StateSpace.Facts] [Recenter.Laws]

/-- A séance equipped with a boundary seeding rule. -/
structure Medium (f : SelectedScales p) (w : Waist p) (E : StateFamily f) (H : ClosedPairs f w E)
    (B : f.I → p.P → Broadcast) (A : f.I → p.P → StateSpace) (T : Relay f E B A)
    extends SampleRelation (f.venue A) (f.lens w) where
  hear (X : Wire (f.venue A)) (x : X.Family Phase) (a) :
    Positive x →
    H.admissiblePair (p.block X.carrier) (fun i s θ => (T i s).record (x s i θ.tip)) →
    Samples x a → boundary.Related X a

variable {f : SelectedScales p} {w : Waist p} {E : StateFamily f} {H : ClosedPairs f w E}
  {B : f.I → p.P → Broadcast} {A : f.I → p.P → StateSpace} {T : Relay f E B A}

/-- The seeding rule using user instances on band registers. -/
lemma Medium.hear_band (M : Medium f w E H B A T) (X : Wire (f.venue A))
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
    (x : X.Family Phase) (a)
    (hx : Positive x)
    (hh : H.admissiblePair (bandRack X.carrier) (fun i s θ =>
      run (p.readout X.carrier (f.n i)) ((T i s).record (x s i θ.tip))))
    (hs : Samples x a) :
    M.boundary.Related X a :=
  M.hear X x a hx ((H.admissiblePair_perm_iff (p.readLabel X.carrier) _).mp hh) hs

end

class Correspondence : Prop where
  supplies [StateSpace.Facts] [Recenter.Laws] {p : Plan} {f : SelectedScales p}
    {w : Waist p} {E : StateFamily f} {H : ClosedPairs f w E}
    (hd : H.Detect) {B : f.I → p.P → Broadcast} {A : f.I → p.P → StateSpace}
    (T : Relay f E B A) :
    Nonempty (Medium f w E H B A T)

end Calibration

end OAI.NumberTheory.Transcendence.Schanuel

end
end

/-!
## Disk detection consequences

Center distances aren't merely close between packets; they converge.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing.ClosedPairs

open Filter CAT Calibration Metric Topology

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f}
    {H : ClosedPairs f w E} {X : Rack} {d e : DiskFamily f E X}

lemma NiceDisk.bounded (hd : H.NiceDisk d) :
    ∃ C : ℝ, ∀ᶠ i in f.V, ∀ s z, z ∈ closedBall (0 : ℂ) 1 →
      dist (d i s z) (StateLimit.cold (E i s) _) ≤ C := by
  obtain ⟨C, h⟩ := H.bounded hd.admissiblePair
  refine ⟨C, h.mono fun i hi s => ?_⟩
  refine ((hd.hol i s).psh_dist (.const _ _)).le_const_closedBall one_pos ?_
  intro z hz
  have h := hi s (fun _ => (false, ⟨z, hz⟩))
  rw [stills, Phases.tip_const] at h
  exact h

lemma Detect.tendsto (det : H.Detect) (hd : H.NiceDisk d) (he : H.NiceDisk e) :
    ∃ a : ℝ, ∀ t : p.P, Tendsto (fun i => dist (d i t 0) (e i t 0)) f.V (𝓝 a) := by
  cases isEmpty_or_nonempty p.P
  · exact ⟨0, fun s => isEmptyElim s⟩
  obtain ⟨s⟩ := ‹Nonempty p.P›
  obtain ⟨C, hc⟩ := hd.bounded
  obtain ⟨C', hc'⟩ := he.bounded
  let D t i := dist (d i t 0) (e i t 0)
  have h : Set.Icc 0 (C + C') ∈ f.V.map (D s) :=
    (hc.and hc').mono fun i hi =>
      ⟨dist_nonneg, (dist_triangle_right ..).trans (add_le_add
        (hi.1 s 0 (mem_closedBall_self zero_le_one))
        (hi.2 s 0 (mem_closedBall_self zero_le_one)))⟩
  obtain ⟨a, _, ha : Tendsto (D s) f.V (𝓝 _)⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  refine ⟨a, fun t => ?_⟩
  apply ha.congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [det hd he (ε/2) (half_pos hε)] with i hi
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, Real.dist_eq]
  exact (hi s t).trans_lt (half_lt_self hε)

end OAI.NumberTheory.Transcendence.Schanuel.Pairing.ClosedPairs

end
end

/-!
## Building the medium

The admissiblePair-after-recording predicate has the full calculus of a
`DiskDiagram.Calibration`: everything translates directly via a
transmission's recording rules, with deterministic distance
scaling on each band.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration.Correspondence

open StateSpace CAT Pairing Circuit Filter Metric DiskDiagram

section

variable [StateSpace.Facts] [Recenter.Laws]
variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f} (H : ClosedPairs f w E)
  {B : f.I → p.P → Broadcast} {A : f.I → p.P → StateSpace} (T : Relay f E B A)

local notation "R" => f.venue A
local notation "L" => f.lens w
local notation "blk(" X ")" => p.block (Wire.carrier X)
local notation "𝔻" => closedBall (0 : ℂ) 1

noncomputable abbrev tape {X : Wire R} (x : X.Family Phase) : Family f E blk(X) :=
  fun i s θ => (T i s).record (x s i θ.tip)

abbrev Paired (X : Wire R) (x : X.Family Phase) :=
  H.admissiblePair blk(X) (tape T x)

omit [StateSpace.Facts] in
private lemma anchor (X : Wire R) (t : ℝ) (ht : 0 ≤ t) :
    Paired H T X (fun s i _ => (A i s).anchor (X.lab i) t) := by
  have hx := f.sized_block X.carrier X.narrow
  have hg : H.admissiblePair blk(X) (.ghz _ _ _
      (fun n => p.K n * 0) (fun n => p.K n * t)) := by
    refine H.ghz_small hx (.of_forall fun n => (p.warm_block _ n).1)
      _ _ ⟨t, .of_forall fun n => ?_⟩
    have ht' := mul_nonneg (p.K_pos n).le ht
    rw [mul_zero, mul_comm t]
    exact ⟨neg_nonpos.mpr ht', ht', le_rfl⟩
  exact H.of_eventually hg (.of_forall fun i s _ => (T i s).record_anchor _ ht)

private lemma tensor (X Y : Wire R) (x : X.Family Phase) (y : Y.Family Phase)
    (hx : Positive x) (hy : Positive y) :
    Paired H T (X.prod Y) (fun s i p => x s i p ⊠ y s i p) ↔
      Paired H T X x ∧ Paired H T Y y := by
  obtain ⟨u, hx⟩ := hx
  obtain ⟨v, hy⟩ := hy
  let e : Perm (blk(X).prod blk(Y)) blk(X.prod Y) :=
    fun n => (p.pattern n).zipEquiv _ _
  unfold Paired
  rw [← H.admissiblePair_pack_iff, ← H.admissiblePair_perm_iff e]
  refine iff_of_eq <| congrArg (H.admissiblePair _) ?_
  funext i s θ
  exact (T i s).record_pack ((hx s i θ.tip).mono le_rfl (le_max_left _ _))
    ((hy s i θ.tip).mono le_rfl (le_max_right _ _))

private lemma perm (X Y : Wire R) (x : X.Family Phase) (e : ∀ n, X n ≃+ Y n)
    (hx : Positive x) (hx' : Paired H T X x) :
    Paired H T Y (fun s i p => run (e (f.n i)).toEquiv (x s i p)) := by
  obtain ⟨_, hx⟩ := hx
  let E : Perm blk(X) blk(Y) := fun n => (p.pattern n).embedEquiv (e n).toEquiv
  exact H.of_eventually (H.perm E hx') (.of_forall fun i s θ =>
    (T i s).record_run (hx s i θ.tip) _)

private lemma paired_chord (X : Wire R) (x y : X.Family Phase) (t : unitInterval)
    (hx : Positive x) (hy : Positive y) (hx' : Paired H T X x) (hy' : Paired H T X y) :
    Paired H T X (fun s i p => chord (x s i p) (y s i p) t) := by
  obtain ⟨u, hx⟩ := hx
  obtain ⟨v, hy⟩ := hy
  exact H.of_eventually (H.chord hx' hy' t) (.of_forall fun i s θ =>
    (T i s).record_chord ((hx s i θ.tip).mono le_rfl (le_max_left _ _))
      ((hy s i θ.tip).mono le_rfl (le_max_right _ _)) _)

private lemma paired_approx (X : Wire R) (x : X.Family Phase) (hx : Positive x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, Positive y ∧ Paired H T X y ∧ DiskDiagram.Close x y ε) :
    Paired H T X x := by
  obtain ⟨u, hx⟩ := hx
  refine H.closed fun ε hε => ?_
  obtain ⟨y, ⟨v, hy⟩, hy', c⟩ := h _ (pow_pos hε 2)
  refine ⟨tape T y, hy', ?_⟩
  filter_upwards [eventually_all.mpr c] with i hi s θ
  refine le_of_sq_le_sq ?_ hε.le
  exact ((T i s).dist_record_sq ((hx s i θ.tip).mono le_rfl (le_max_left _ _))
    ((hy s i θ.tip).mono le_rfl (le_max_right _ _))).trans_le (hi s θ.tip)

noncomputable abbrev film {X : Wire R} (d : X.Family ℂ) : ClosedPairs.DiskFamily f E blk(X) :=
  fun i s z => (T i s).record (d s i z)

omit [StateSpace.Facts] in
private lemma nice {X : Wire R} {d : X.Family ℂ} (hd : Spot L d) (pos : Spot.Pos d)
    (h : Paired H T X (sample L d)) : H.NiceDisk (film T d) := by
  obtain ⟨u, pos⟩ := pos
  refine ⟨fun i s => (T i s).wholo_record (hd.hol s i) (pos s i), h, ?_⟩
  intro ε hε
  choose D hD using fun s => hd.center s _ (pow_pos hε 2)
  obtain ⟨C, hC⟩ := (Set.finite_range D).bddAbove
  have hp : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨_, hp, ?_⟩
  filter_upwards [eventually_all.mpr hD] with i hi s z hz
  have hz' : z ∈ 𝔻 := by
    rw [mem_closedBall, dist_zero_right]
    exact hz.trans <| Real.exp_le_one_iff.mpr <| mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hp.le) (p.K_pos _).le
  refine le_of_sq_le_sq ?_ hε.le
  refine ((T i s).dist_record_sq (pos s i z hz')
    (pos s i 0 (mem_closedBall_self zero_le_one))).trans_le (hi s z hz' ?_)
  exact hz.trans ((L).anti _ ((hC (Set.mem_range_self s)).trans (le_max_left _ _)))

private lemma test (det : H.Detect)
    (X : Wire R) (d e : X.Family ℂ)
    (hd : Spot L d) (he : Spot L e) (dp : Spot.Pos d) (ep : Spot.Pos e)
    (hd' : Paired H T X (sample L d)) (he' : Paired H T X (sample L e)) (s t : p.P) :
    (R).eval (fun i => dist (d s i 0) (e s i 0) ^ 2) =
      (R).eval (fun i => dist (d t i 0) (e t i 0) ^ 2) := by
  obtain ⟨a, ha⟩ := det.tendsto (nice H T hd dp hd') (nice H T he ep he')
  obtain ⟨u, dp⟩ := dp
  obtain ⟨v, ep⟩ := ep
  have hz : (0 : ℂ) ∈ 𝔻 := mem_closedBall_self zero_le_one
  have ht r : (R).eval (fun i => dist (d r i 0) (e r i 0) ^ 2) =
      algebraMap ℝ _ (a ^ 2) :=
    (R).eval_tendsto_iff.mpr (((ha r).pow 2).congr fun i =>
      (T i r).dist_record_sq ((dp r i 0 hz).mono le_rfl (le_max_left _ _))
        ((ep r i 0 hz).mono le_rfl (le_max_right _ _)))
  exact (ht s).trans (ht t).symm

def calibration (det : H.Detect) : Calibration R L where
  Paired := Paired H T
  anchor := anchor H T
  tensor := tensor H T
  run := perm H T
  chord := paired_chord H T
  approx := paired_approx H T
  test := test H T det

end

public theorem of_estimates : SampleCorrespondence → Correspondence := by
  intro h
  refine ⟨?_⟩
  intro _ _ _ _ _ _ H hd _ _ T
  obtain ⟨S, hS⟩ := h.provides _ _ (calibration H T hd)
  exact ⟨⟨S, hS⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel.Calibration.Correspondence
