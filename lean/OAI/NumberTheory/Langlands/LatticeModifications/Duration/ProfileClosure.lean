module

public import OAI.NumberTheory.Langlands.LatticeModifications.DayKit.Kit
public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Exact
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.SessionClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Duration.FlatClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Accuracy
import OAI.NumberTheory.Langlands.LatticeModifications.Duration.ExactApprox
import OAI.NumberTheory.Langlands.BF.SingularClosure
import OAI.NumberTheory.Langlands.FBLMSConv
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Flat profiles for headliners
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open ArithmeticIntersections Arith Filter

variable [DayKit] {B : Base} [B.Valid] [SlopeTensor B.R]
  {T : PlaceTower} {K : LabelKit} {R : RateAtlas K} {f : Festival B T R}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {r : Station I l y} {A : Badges} {U : UFrame I} {q : Filter I}
  {W : I → ℝ} {d : I → Badge → ℝ}

public theorem criterion (hf : f.Headliner) (hr : r.Valid U A)
    (hw : ∀ᶠ i in U.f, 0 < W i)
    (hd : ∀ᶠ i in U.f, ∀ b ∈ A, 0 < d i b) :
    FlatCriterion f r A U W d := by
  have := haveTrajectory
  obtain ⟨_,⟨e⟩,-⟩ := PressureRoots.sessions hf S p
  exact flatCriterion hf e hr hw hd

variable (hf : f.Headliner) (hw : ∀ᶠ i in q, 0 < W i)
  (h : ∀ U : UFrame I, U.f ≤ q → ∃ s v,
    let t := { r with s0 := s, v0 := v }
    t.Valid U A ∧ Flexible t A U W d)

include hf hw h

public theorem profiles : Profiles f r A q W d := by
  apply Profiles.of_ultra
  intro U le
  obtain ⟨s,v,hr,flex⟩ := h U le
  let t := { r with s0 := s, v0 := v }
  have g : Profiles f t A U.f W d := by
    have w := hw.filter_mono le
    apply Flat.profiles w
    exact (criterion hf hr (w.mono fun _ wp => mul_pos two_pos wp) flex.positive).flat.mpr
      (fun _ => flex.double_width)
  exact fun n ε he => (g n ε he).mono fun _ b X hX => b X ⟨hX.tier,hX.inside⟩

public theorem exact_profiles : ExactProfiles f r A q W d := by
  have := haveTrajectory
  have := hf.blue
  have := hf.lift
  constructor
  · obtain ⟨cen,h,-⟩ := PressureRoots.sessions hf S p
    exact ⟨cen,h⟩
  refine fun cen e n ε he => mem_iff_ultrafilter.mpr fun u le => ?_
  obtain ⟨s,v,hr,flex⟩ := h ⟨u⟩ le
  exact (exactSeats hr (hw.filter_mono le) flex (hf.ready p)
    (tautPlayback hf e hr) (fun _ => FB.convolution _) n ε he).mono fun _ b X hX =>
      b X ⟨hX.tier,hX.inside⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
