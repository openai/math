module

public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Keeping strict orders
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I} {A : Badges}

lemma FieldSetup.ordered_open (p : Nat.Primes) (a : S.QuakeShape) (s : Bool) :
    IsOpen {t | Ordered p a s t} :=
  isOpen_iff_mem_nhds.mpr fun _ (h : Ordered p a s _) =>
    h.1.eventually.and h.2.eventually

lemma Schedule.Limit.keep_strict {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {s : I → Schedule c} {t : Schedule c} {p : ℕ} {order}
    (h : Schedule.Limit U A s t) (ht : t.Strict p order A) :
    ∀ᶠ i in U.f, (s i).Strict p order A := by
  refine (eventually_all_finset _).mpr fun b hb => ?_
  filter_upwards [h.side b hb,
    (h.color b hb).eventually ((ht b hb).1.eventually.and (ht b hb).2.eventually)] with i e k
  rw [e]
  exact k

lemma Station.Valid.keeps_strict {r : Station I l y} (h : r.Valid U A) :
    ∀ᶠ i in U.f, (r.s i).Strict p (fun z => (y z).order) A :=
  h.s.keep_strict h.strict

end OAI.NumberTheory.Langlands.LatticeModifications
