module

public import OAI.NumberTheory.Langlands.OrbitsPlaceLabel
public import OAI.NumberTheory.Langlands.Displacement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase

/-!
# Restoring prime phases

Each chosen Lie motion of the tower can be enlarged to retain every good
prime for this projection, without changing the label on an all-primes
tape. At every retained prime the displacement agrees **everywhere**,
not just in law, with the projection from the full stabilizers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.Filter ArithmeticIntersections

namespace Tower

variable [HaveCompact] [HaveStabilizers] {B : Base} [B.Valid]
  (T : Tower B) [T.Valid] (q : LieQuotient T.K)

/-- The full-level point of a prime place evaluation. -/
def primePt (p : Nat.Primes) (e : B.P.Eval p) : PlacePt T.K :=
  (Level.full : T.Level).compactPt (some p) e

theorem continuous_primePt (p : Nat.Primes) : Continuous (T.primePt p) :=
  (Level.full : T.Level).continuous_compactPt (some p)

@[simp] theorem rational_primePt (p : Nat.Primes) (e) :
    (T.primePt p e).rational = FinPlace.ratEquiv.symm p :=
  (PlacePt.rational_eq_label _).trans
    (congrArg Place.ratEquiv.symm (Level.label_compactPt (some p) e))

theorem range_primePt (p : Nat.Primes) :
    Set.range (T.primePt p) = {x : PlacePt T.K | x.rational = FinPlace.ratEquiv.symm p} := by
  ext x
  change x.asCompactPt ∈ Set.range ((Level.full : T.Level).compactPt (some p)) ↔
    x.rational = Place.ratEquiv.symm (some p)
  rw [Level.range_compactPt, x.rational_eq_label, Equiv.apply_eq_iff_eq]
  rfl

open Classical in
def restored : PrimeMotion B.P q.G where
  retained := {p | goodPrime T.K (FinPlace.ratEquiv.symm p) {k | q.proj k = 1}}
  h p :=
    if goodPrime T.K (FinPlace.ratEquiv.symm p) {k | q.proj k = 1} then
      fun e => q.proj (T.primePt p e).displacement
    else fun _ => 1

theorem mem_restored (p) :
    p ∈ (T.restored q).retained ↔ goodPrime T.K (FinPlace.ratEquiv.symm p) {k | q.proj k = 1} :=
  Iff.rfl

theorem restored_h {p} (hp : p ∈ (T.restored q).retained) (e) :
    (T.restored q).h p e = q.proj (T.primePt p e).displacement :=
  congrFun (ite_eq_left ((T.mem_restored q p).mp hp)) e

theorem exists_restored_h {p} (hp : p ∈ (T.restored q).retained)
    {x : PlacePt T.K} (hx : x.rational = FinPlace.ratEquiv.symm p) :
    ∃ e, (T.restored q).h p e = q.proj x.displacement := by
  have hm : x ∈ Set.range (T.primePt p) := by rw [T.range_primePt]; exact hx
  obtain ⟨e,rfl⟩ := hm
  exact ⟨e,T.restored_h q hp e⟩

theorem restored_continuous_h (p) : Continuous ((T.restored q).h p) := by
  simp only [restored]
  split
  · rename_i h
    exact h.continuousOn_displacement.comp_continuous (T.continuous_primePt p)
      (fun e => T.rational_primePt p e)
  · exact continuous_const

/-- The displacement formula for the original motion. -/
class Restores : Prop where
  motion_retained_subset (q : LieQuotient T.K) :
    (T.motion q).retained ⊆ (T.restored q).retained
  motion_h_eq (q : LieQuotient T.K) {p} (hp : p ∈ (T.motion q).retained) (e) :
    (T.motion q).h p e = q.proj (T.primePt p e).displacement

/-- Phase restoration. -/
class RestoresPhase : Prop extends T.Restores where
  restored_isLevel (q : LieQuotient T.K) : (T.restored q).IsLevel
  restored_phase (q : LieQuotient T.K) {L} {t : Tape B.P L} {l : t.Label q.G} :
    l.Phase (T.motion q) → t.Full → t.uses = Set.univ → l.Phase (T.restored q)

export Restores (motion_retained_subset motion_h_eq)
export RestoresPhase (restored_isLevel restored_phase)

open _root_.MeasureTheory

omit [B.Valid] [HaveCompact] [HaveStabilizers] in
theorem motion_law_ae_range {p} (hp : p ∈ (T.motion q).retained) :
    ∀ᵐ g ∂(T.motion q).law p, g ∈ Set.range ((T.motion q).h p) := by
  have hc := (Valid.level q).continuous_h p hp
  rw [(T.motion q).law_eq_map p hc.aemeasurable]
  exact (ae_map_iff hc.aemeasurable (isCompact_range hc).measurableSet).mpr
    (Eventually.of_forall fun _ => Set.mem_range_self _)

variable [T.Restores]

theorem motion_ae_isConj {p} (hp : p ∈ (T.motion q).retained)
    {x : PlacePt T.K} (hx : x.rational = FinPlace.ratEquiv.symm p) :
    ∀ᵐ g ∂(T.motion q).law p, IsConj g (q.proj x.displacement) := by
  have hg := (T.mem_restored q p).mp (T.motion_retained_subset q hp)
  filter_upwards [T.motion_law_ae_range q hp]
  rintro _ ⟨e,rfl⟩
  obtain ⟨z,hz⟩ := (x.rational_eq (T.primePt p e)).mp (by simp [hx])
  rw [T.motion_h_eq q hp, ← hz, hg.displacement_smul hx]
  exact (isConj_iff.mpr ⟨_,rfl⟩).symm

theorem restored_h_eq_motion {p} (hp : p ∈ (T.motion q).retained) :
    (T.restored q).h p = (T.motion q).h p :=
  funext fun e => (T.restored_h q (T.motion_retained_subset q hp) e).trans
    (T.motion_h_eq q hp e).symm

theorem restored_retained_cofinite : (T.restored q).retained ∈ cofinite :=
  mem_of_superset (Valid.retained_cofinite _) (T.motion_retained_subset q)

theorem proj_restored : T.Proj (T.restored q) (TimeGroup.map q.proj) := by
  refine ⟨q, .id _, ⟨.id, ?_⟩, rfl⟩
  filter_upwards [(Valid.level q).retained_mem] with p hp e
  simp only [PrimeMotion.alpha, T.restored_h_eq_motion q hp]
  rfl

end Tower

class HaveRestoration : Prop extends HavePrimeDistribution, HaveCompact where
  restoresPhase {B : Base} [B.Valid] (T : Tower B) [T.Valid] : T.RestoresPhase

attribute [instance] HaveRestoration.restoresPhase

end OAI.NumberTheory.Langlands.FundamentalCurve
