module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSeatedAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Camouflage
public import OAI.NumberTheory.Langlands.HostSetup
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.GuestLift

/-! # Vertical renewal by changing presentation -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ED ArithmeticIntersections Arith

variable [Division]
variable [BasedUniqueAPI] [RelAPI]
variable [BasedLiftAPI false] [BasedTestAPI]
variable [DanceFloorAPI] [SeatedAPI]

section Proof
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {I : Type} {U : UFrame I}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable {p : Passage U (fun _ => R) S} {f : Map R S}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable {d : Type} [Fintype d]

omit [DanceFloorAPI] [SeatedAPI] in
theorem vertical_of_code [U.CI] (floor : DanceFloor m)
    (code : ∀ D : Raise I m false d, D.Valid p s' → ∃ F, D.Renews p l' m' s' F)
    {c : Bool} {D : Raise I m c d} (hd : D.Valid p s') :
    ∃ F, D.Renews p l' m' s' F := by
  cases c
  · exact code D hd
  obtain ⟨Y,hy⟩ := Camouflage.possible (U := U) floor D.X
  let D' : Raise I m false d := ⟨Y,D.v,D.c,D.r⟩
  have hd' : D'.Valid p s' := by
    obtain ⟨A,l,ha⟩ := hd.lands
    exact ⟨hd.zero,A,hy.twist floor D.v D.c l,ha⟩
  obtain ⟨F,v⟩ := code D' hd'
  refine ⟨F,v.toValid,v.shift_eq,?_⟩
  intro x y a k
  refine v.mixed ⟨k.lands,k.continuous,?_⟩
  intro z t ht
  obtain ⟨A,l,ha⟩ := k.pair ht
  exact ⟨A,hy.moved floor D.v D.c ht l,ha⟩

theorem SeatedAPI.vertical [U.CI] (h : ScalarRunner p f l m s l' m' s')
    {c : Bool} {D : Raise I m c d} (hd : D.Valid p s') :
    ∃ F, D.Renews p l' m' s' F := by
  refine vertical_of_code h.left.floor ?_ hd
  intro D₀ d
  obtain ⟨_,F,_,_,v,_⟩ := SeatedAPI.renewal h d
  exact ⟨F,v⟩

end Proof

theorem VerticalAPI.complete [Division.Laws] [PencilExtension.{0}]
    [HeightAPI] [SetupPricesAPI] [PennantAPI] [ParadeAPI] [ParadeLiftAPI] :
    VerticalAPI where
  renewal h _ _ _ _ hd := SeatedAPI.vertical h hd
  lift h _ _ _ _ hd x a hc hn ha := by
    obtain ⟨_,v⟩ := SeatedAPI.vertical h hd
    exact (h.right.host h.right_valid).lift v x a hc hn ha false

end OAI.NumberTheory.Langlands.FundamentalCurve
