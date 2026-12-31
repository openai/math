module

public import OAI.NumberTheory.Langlands.BUP.UltraPre
public import OAI.NumberTheory.Langlands.TriCat.Thick
public import OAI.NumberTheory.Langlands.DG.DGCat.PiStable
import OAI.NumberTheory.Langlands.DG.DGCat.RestrictStable
import OAI.NumberTheory.Langlands.TriCat.StableOrth
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic
import OAI.NumberTheory.Langlands.MassSplit

/-!
# The pre-localization category and Verdier kernel
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits DG Filter
open scoped ZeroObject

lemma DelayedPrice.mass_le_of_retract {T : TriCat.{0}} (d : DelayedPrice T)
    {X Y : T} (r : Retract X Y) : d.mass X ≤ d.mass Y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨P, _, f, m⟩ := d.approx _ (Set.finite_singleton Y) hε
  exact (f.mass X).trans ((P.mass_le_of_retract r).trans (m Y rfl))

namespace BUP

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {s : Series U C}

lemma Matches.bulk_stable (m : K.Matches s) : (DGCat.pi C).triCat.Stable K.Bulk := by
  apply TriCat.Stable.of_susp
  · exact m.bulk.mpr (s.bulk_isZero (Eventually.of_forall fun i =>
      (DGCat.piProj C i).exact.isZero (isZero_zero _)))
  · intro X Y t
    erw [m.bulk, m.bulk]
    exact s.bulk_susp_iff (Eventually.of_forall fun i => t.map (DGCat.piProj C i).exact)
  · exact fun t x z => m.bulk.mpr (s.bulk_ext (Eventually.of_forall fun i =>
      t.map (DGCat.piProj C i).exact) (m.bulk.mp x) (m.bulk.mp z))

lemma Matches.pre_isStable (m : K.Matches s) : Stable K.pre :=
  (DGCat.pi C).stable_restrict m.bulk_stable

lemma kernel_thick_of_neg [Stable K.pre]
    (m : ∀ x : K.pre.Obj, K.kernel x ↔ s.Neg x.1) :
    K.pre.triCat.Thick K.kernel := by
  constructor
  · apply TriCat.Stable.of_susp
    · exact (m _).mpr (s.neg_isZero (Eventually.of_forall fun i =>
        (K.eval i).exact.isZero (isZero_zero _)))
    · intro X Y t
      rw [m, m]
      exact s.neg_susp_iff (Eventually.of_forall fun i => t.map (K.eval i).exact)
    · exact fun t x z => (m _).mpr (s.neg_ext (Eventually.of_forall fun i =>
        t.map (K.eval i).exact) ((m _).mp x) ((m _).mp z))
  · intro x y r hy
    exact (m _).mpr (squeeze_zero' (Eventually.of_forall fun i => (s.d i).mass_nonneg _)
      (Eventually.of_forall fun i => (s.d i).mass_le_of_retract (r.map (K.eval i).h))
      ((m _).mp hy))

lemma Matches.kernel_thick (m : K.Matches s) [Stable K.pre] :
    K.pre.triCat.Thick K.kernel :=
  kernel_thick_of_neg (s := s) fun x => m.neg x.2

variable (U C) (P : Prices C)

lemma large_bulk_stable : (DGCat.pi C).triCat.Stable (large U C P).Bulk := by
  apply TriCat.Stable.of_susp
  · refine ⟨0, 0, Eventually.of_forall fun i => ?_⟩
    have z := (DGCat.piProj C i).exact.isZero (isZero_zero _)
    exact ⟨(P i).high_zero 0 z, (P i).low_zero 0 z⟩
  · intro X Y t
    constructor
    · rintro ⟨a, b, h⟩
      refine ⟨a-1, b-1, h.mono fun i hi => ?_⟩
      have s := t.map (DGCat.piProj C i).exact
      exact ⟨((P i).high_susp s).mp (by simpa using! hi.1),
        ((P i).low_susp s).mp (by simpa using! hi.2)⟩
    · rintro ⟨a, b, h⟩
      refine ⟨a+1, b+1, h.mono fun i hi => ?_⟩
      have s := t.map (DGCat.piProj C i).exact
      exact ⟨((P i).high_susp s).mpr hi.1, ((P i).low_susp s).mpr hi.2⟩
  · rintro X Y Z t ⟨a, b, x⟩ ⟨a', b', z⟩
    refine ⟨min a a', max b b', ?_⟩
    filter_upwards [x, z] with i xi zi
    have x' := xi.mono (min_le_left a a') (le_max_left b b')
    have z' := zi.mono (min_le_right a a') (le_max_right b b')
    have s := t.map (DGCat.piProj C i).exact
    exact ⟨(P i).high_ext s x'.1 z'.1, (P i).low_ext s x'.2 z'.2⟩

lemma large_pre_isStable : Stable (large U C P).pre :=
  (DGCat.pi C).stable_restrict (large_bulk_stable ..)

lemma large_kernel_thick [Stable (large U C P).pre] :
    (large U C P).pre.triCat.Thick (large U C P).kernel :=
  kernel_thick_of_neg (s := series U P) fun _ => .rfl

end BUP
end OAI.NumberTheory.Langlands
