module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts
public import OAI.NumberTheory.Langlands.WireSys.Sub.IsInclusion.Inclusion
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.LevelAPI
import OAI.NumberTheory.Langlands.PostIso
import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts.HeightFactsProof
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.Base.BaseInputs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.ResolutionLift

/-! A height package before any tower: refinement across motion levels. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts

open ArithmeticIntersections Arith ED WireSys

variable [Division] {B : Base} [B.R.NeutralTensor]
    {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

local notation "s" => B.scalar

/-- Height facts and coherence across a transition from m to n. -/
public structure Motion (m : PrimeMotion B.P G) (n : PrimeMotion B.P H)
    (f : TimeGroup G →ₜ* TimeGroup H) : Prop where
  facts (c) : Holds m.D s c
  le {c d : Bool} : c ≤ d → n.height s c ≤ m.height s d
  action {c d : Bool} (h : c ≤ d) (z : TimeGroup G)
    (u : n.height s c) (v : m.height s d) (eq : u.val = v.val) :
    ((n.heightRep s c).ρ (f z)⁻¹ u).val = ((m.heightRep s d).ρ z⁻¹ v).val
  inclusion {c d : Bool} : c ≤ d →
    ∃ i : BasedMap (n.horiz c).F (m.horiz d).F, n.D.sub.IsInclusion m.D.sub i
  refinement {c d : Bool} (i : BasedMap (n.horiz c).F (m.horiz d).F)
      (hi : n.D.sub.IsInclusion m.D.sub i)
      {e : Type} [Fintype e] {A : Diagram e (n.horiz c).R.B} :
    Family (n.scalar s c) A →
    Family (m.scalar s d) (A.post i.bundleAF) ∧
      ∀ x, (n.D.sub.hvec s c A x).val = (m.D.sub.hvec s d (A.post i.bundleAF) x).val

public theorem motion
    [Division.Laws] [PencilExtension.{0}] [LevelAPI] [B.Valid]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    [MeasurableSpace H] [BorelSpace H] [IsCompactLie H]
    {m : PrimeMotion B.P G} {n : PrimeMotion B.P H}
    (hm : m.IsLevel) (hn : n.IsLevel) {f : TimeGroup G →ₜ* TimeGroup H}
    (hf : m.Transition n f) :
    Motion m n f := by
  let := BasedTestAPI.proved
  let := Resolutions.proved
  let := BasedLifts.proved
  let := BasedUniqueAPI.proved
  let := heightAPI
  obtain ⟨hs,_,amb,form⟩ := B.heightInputs
  have setup {S : Type} [Group S] [TopologicalSpace S]
      [MeasurableSpace S] [BorelSpace S] [IsCompactLie S]
      {p : PrimeMotion B.P S} (hp : p.IsLevel) (c : Bool) :
      p.D.HeightSetup s c := by
    have a := LevelCoverAPI.cover B p hp
    exact ⟨inferInstance, hs, inferInstance, a.scales, a.continuous, fun _ => form⟩
  have facts_m (c) := holds (setup hm c)
  have facts_n (c) := holds (setup hn c)
  have q := hf.quotient hm hn
  refine ⟨facts_m, fun h => ((setup hm _).inclusion q.sub_le h).le, ?_, ?_, ?_⟩
  · intro c d h z
    exact (setup hn _).match_of_le (setup hm _) q.sub_le h (f z) z
      (by simp only [TimeGroup.scale, hf.fst])
      (fun _ _ hp => (q.eval z hp).symm)
  · intro c d h
    exact Sub.exists_inclusion q.sub_le h (facts_n c).valid (facts_m d).valid
  · intro c d i hi e _ A ha
    exact ⟨(Sub.based_similarity hs i).horiz ha,
      hi.hvec hs (facts_n c).valid (facts_m d).valid ha⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts
