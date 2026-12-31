module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Scalary.CloudBill
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Summer

/-!
# Thread performers are scalar
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG PIT Supply _root_.CategoryTheory ArithmeticShtukas.Mountain ArithmeticShtukas.Detect.Signal

variable {I : Type} {U : UFrame I}

namespace Lab.Venue.Revel

variable {ι : Type} {L : Lab ι} {V : L.Venue} {B : I → Bench}
    {S : Performance V.C (Bench.thread U B)}
    (h : V.Revel Bench.Thread.wt S)

include h

lemma scalary (a : Bench.thread U B) (ha : 0 < Bench.Thread.wt a)
    (P : ℝ → Price V.C.triCat) :
    Scalary P (S.actor a).h (Bench.Thread.wt a) := by
  obtain ⟨m,q⟩ := h.wave
  let w := Bench.weight U B
  have f : ∀ r, 0 < r → ∃ a, w.mass a = r :=
    fun _ hr => Bench.Thread.width U B _ hr.le
  exact Scalary.actor S w.nonneg w.add w.one f (@q) P
    (fun _ _ => Scalary.actor_bills S w.nonneg w.add w.one f (@q) _) ha

lemma pocket (a : Bench.thread U B) (ha : 0 < Bench.Thread.wt a)
    {b : _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Bow V.C.triCat} (src : ∀ X, Nonempty (b.A.obj X ≅ (S.actor a).ob X))
    (P : ℝ → Price V.C.triCat) : Pocket P b (Bench.Thread.wt a) where
  source := ⟨_, h.scalary a ha P, src⟩
  wear r hr := by
    obtain ⟨a,rfl⟩ := Bench.Thread.width U B r hr.le
    exact ⟨_, h.scalary a hr P⟩

end Lab.Venue.Revel

namespace Emission.Years.Sweet

variable {K : Ac.{0}} [Tensor K] {S : Theme I}
    {x : Years K S} {F : Face} {m : S.Records}
    [SummerLaw] [Serre.Available.{0}]
    (h : x.Sweet U F m) (c : Seal.Mode)

lemma scalary (a : x.choir U) (ha : 0 < Bench.Thread.wt a)
    (P : ℝ → Price (x.venue U c F m).C.triCat) :
    Scalary P ((h.actor c).actor a).h (Bench.Thread.wt a) :=
  (h.revel c).scalary a ha P

end Emission.Years.Sweet

end OAI.NumberTheory.Langlands.LatticeModifications
