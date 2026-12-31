module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bulk
public import OAI.NumberTheory.Langlands.PorcelainRim
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Annual threading

Shortcuts for P5 EP wrapper stages where year-room data is
the input, Air objects should be inferred.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bulk

open Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  (m : Bulk U C) [Serre.Available.{0}]
  {X Y Z : ∀ i, C i}

abbrev thread (f : ∀ i, Mor (X i) (Y i)) : Mor (m.obj X) (m.obj Y) :=
  m.plan.map _ _ f

abbrev shard (s : ∀ i, Sb (X i)) : Sb (m.obj X) :=
  m.plan.sub _ s

abbrev iris (q : ∀ i, Sq (X i) (Y i)) : Sq (m.obj X) (m.obj Y) :=
  m.plan.sq _ _ q

theorem thread_seq (f : ∀ i, Mor (X i) (Y i)) (g : ∀ i, Mor (Y i) (Z i)) :
    (m.thread f) ≫ₐ (m.thread g) = m.thread (fun i => f i ≫ₐ g i) :=
  (ULPlan.map_seq ..).symm

theorem iris_rim (q : ∀ i, Sq (X i) (Y i)) (b) :
    (m.iris q).rim b = m.shard fun i => (q i).rim b := by
  cases b
  · exact ULPlan.sq_hi ..
  · exact ULPlan.sq_lo ..

theorem iris_pull (q : ∀ i, Sq (X i) (Y i)) (s : ∀ i, Sb (Y i)) :
    (m.iris q).pull (m.shard s) = m.shard fun i => (q i).pull (s i) :=
  ULPlan.sq_pull ..

theorem shard_ae {s t : ∀ i, Sb (X i)}
    (h : ∀ᶠ i in U.f, s i = t i) :
    m.shard s = m.shard t :=
  ULPlan.sub_congr_ae _ _ h

theorem thread_ae {f g : ∀ i, Mor (X i) (Y i)}
    (h : ∀ᶠ i in U.f, f i = g i) :
    m.thread f = m.thread g :=
  ULPlan.map_congr_ae _ _ _ h

theorem shard_mono {s t : ∀ i, Sb (X i)}
    (h : ∀ᶠ i in U.f, s i ≤ t i) :
    m.shard s ≤ m.shard t :=
  ULPlan.sub_mono_ae _ _ h

theorem shard_sup (s t : ∀ i, Sb (X i)) :
    (m.shard fun i => s i ⊔ t i) = m.shard s ⊔ m.shard t :=
  ULPlan.sub_sup ..

theorem thread_range (f : ∀ i, Mor (X i) (Y i)) :
    (m.thread f).range = m.shard fun i => (f i).range :=
  (ULPlan.sub_range ..).symm

theorem thread_sub (f g : ∀ i, Mor (X i) (Y i)) :
    m.thread f - m.thread g = m.thread fun i => f i - g i :=
  (ULPlan.map_sub ..).symm

/-- Annual clearance via a common low. -/
theorem thread_clear {f g : ∀ i, Mor (X i) (Y i)} {j : ∀ i, Sb (Y i)}
    {s : Sb (m.obj X)} {t : Sb (m.obj Y)}
    (l : m.shard j ≤ t)
    (h : ∀ᶠ i in U.f, (f i - g i).range ≤ j i) :
    (m.thread f - m.thread g).push s ≤ t := by
  rw [thread_sub]
  apply (Mor.push_le_range _ _).trans
  rw [thread_range]
  exact (m.shard_mono h).trans l

end OAI.NumberTheory.Langlands.LatticeModifications.Bulk
