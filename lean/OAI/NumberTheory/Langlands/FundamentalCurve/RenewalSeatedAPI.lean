module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSeat
public import OAI.NumberTheory.Langlands.ED.Landing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Parade
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalVerticalAPI

/-!
# Vertical renewal with carriage

Refinement of `VerticalAPI.renewal` in the uncompleted case.
Also simultaneously on countably many raises with common twist.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {L : ℝ} {I : Type} {U : UFrame I}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable [R.NeutralTensor]
variable {d : Type} [Fintype d]

/-- Comparison data for all slots in a parade, compatible on arrows. -/
structure Seated
    (p : Passage U (fun _ => R) S) (m : PrimeMotion P G) (close : Bool)
    (l : t.Label G) (l' : t'.Label G)
    (c : I → ℝ) (X : I → RelDiagram d (m.horiz close).R)
    (F : Parade Q L G d) where
  seat (W) : RenewSeat p m close l l' c (fun i => X i W) (F W)
  lifts {W V} (f : Division.Arrow W V) :
    (seat W).Lifts (seat V) (fun i => (X i).rel f) (F.map f)

namespace Seated

variable {p : Passage U (fun _ => R) S} {m : PrimeMotion P G} {close : Bool}
variable {l : t.Label G} {l' : t'.Label G} {c : I → ℝ}
variable {X : I → RelDiagram d (m.horiz close).R} {F : Parade Q L G d}

/-- Landing on a slot. -/
def landing (a : Seated p m close l l' c X F) (w) {g} (hg : l'.SlotOK 0 g) :
    Landing p (fun i => (X i).post (m.atSlot close l (w+c i) g)) (F.slot w g) where
  bridge W := (a.seat W).slot w hg
  lifts f := a.lifts f w hg

end Seated
end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED

class SeatedAPI [Division] : Prop where
  many
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ} {I : Type} {U : UFrame I}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
      {p : Passage U (fun _ => R) S} {f : Map R S}
      {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
      [R.NeutralTensor]
      {d : Type} [Fintype d]
      [U.CI] (h : ScalarRunner p f l m s l' m' s')
      {κ : Type} [Countable κ]
      (D : κ → Raise I m false d)
      (hd : ∀ k, (D k).Valid p s')
      (v : Place R) (c : I → ℝ) (hv : ∀ k, (D k).v = v) (hc : ∀ k, (D k).c = c) :
    ∃ (J : Padding I m false) (F : κ → Parade Q L G d)
      (a : ∀ k, Seated p m false l l' (c + J.c)
        (fun i => ((D k).X i).tensor (J.J i)) (F k)),
      J.Valid p v ∧ (∀ k, (D k).Renews p l' m' s' (F k)) ∧
      ∀ k b W V, ((a k).seat W).Carries ((a b).seat V) v

variable [Division] [SeatedAPI]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {I : Type} {U : UFrame I}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable {p : Passage U (fun _ => R) S} {f : Map R S}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable [R.NeutralTensor]
variable {d : Type} [Fintype d]

theorem SeatedAPI.renewal
    [U.CI] (h : ScalarRunner p f l m s l' m' s')
    {D : Raise I m false d} (hd : D.Valid p s') :
    ∃ (J : Padding I m false) (F : Parade Q L G d)
      (a : Seated p m false l l' (D.c + J.c)
        (fun i => (D.X i).tensor (J.J i)) F),
      J.Valid p D.v ∧ D.Renews p l' m' s' F ∧
      ∀ W V, (a.seat W).Carries (a.seat V) D.v := by
  obtain ⟨J, F, a, hJ, hF, ha⟩ := SeatedAPI.many h (fun _ : Unit => D) (fun _ => hd)
    D.v D.c (fun _ => rfl) (fun _ => rfl)
  exact ⟨J, F (), a (), hJ, hF (), ha () ()⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
