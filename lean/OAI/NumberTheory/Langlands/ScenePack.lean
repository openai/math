module

public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
public import OAI.NumberTheory.Langlands.BUP.Tempo
import OAI.NumberTheory.Langlands.Price.Regular.Phase
import OAI.NumberTheory.Langlands.Price.Regular
import OAI.NumberTheory.Langlands.DSeries.Aligned
import OAI.NumberTheory.Langlands.UltraCut

/-! # Packing coefficient prices -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands
open CategoryTheory DG Filter Topology

namespace Price

variable {C : TriCat.{0}} {p : Price C}

theorem IsIntegral.r_int (h : p.IsIntegral) (k : ℤ) (X) : p.r k X = 0 := by
  rw [p.r_split _ (p.cut (k : ℝ) X), p.r_low (p.lower_low ..),
    p.r_ge (h k _ (p.upper_high ..)), zero_add]

theorem Regular.isIntegral_of_r_int (a : p.Regular)
    (h : ∀ (k : ℤ) X, p.r k X = 0) : p.IsIntegral := by
  intro k X x
  refine p.ge_iff_ae.mpr ?_
  filter_upwards [a.high_iff_ae.mp x, (p.phaseLaw X).r_eq_zero_iff.mp (h k X)] with t ht g
  exact le_of_not_gt fun h => g ⟨ht, h⟩

end Price

variable {I : Type} {U : UFrame I}

namespace BUP.MatchesNow

variable [U.CI] [Law] {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {P : Prices C} {K : BUP U C} (m : K.MatchesNow P)

theorem tendsto_r (p : ℝ) (X : K.pre.Obj) :
    Tendsto (fun i => (P i).r p (X.1 i)) U.f (𝓝 (m.fare.r p (K.ob X))) := by
  rw [m.r]
  exact (m.aligned_now X).tendsto_r p

theorem integral (h : ∀ᶠ i in U.f, (P i).IsIntegral) : m.fare.IsIntegral := by
  refine m.complete.regular.isIntegral_of_r_int fun k Y => ?_
  obtain ⟨X, ⟨i⟩⟩ := m.valid.exists_rep Y
  rw [← m.fare.r_iso _ i]
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_r m k X) tendsto_const_nhds
    (h.mono fun _ hi => hi.r_int k _)

end BUP.MatchesNow

namespace LatticeModifications.Metal

variable (U) (M : I → Metal)

abbrev bup : BUP U (fun i => (M i).C) :=
  BUP.now U _ (fun i => (M i).price)

theorem matchesNow : (bup U M).MatchesNow (fun i => (M i).price) :=
  BUP.matches_now U _ _

abbrev pack : Metal where
  C := (bup U M).cat
  price := (matchesNow U M).fare

variable [U.CI] [BUP.Law]

theorem pack_good' (h : ∀ᶠ i in U.f, (M i).Good) : (pack U M).Good where
  integral := (matchesNow U M).integral (h.mono fun _ hi => hi.integral)
  complete := (matchesNow U M).complete

variable {U M}

theorem pack_good (h : ∀ i, (M i).Good) : (pack U M).Good :=
  pack_good' U M (.of_forall h)

variable {N : Metal}

theorem Good.shows_pack (h : N.Good) :
    (bup U (fun _ => N)).diagonal.Shows N.price (pack U (fun _ => N)).price 1 :=
  (matchesNow U _).diagonal_shows h.complete.regular

end LatticeModifications.Metal
end OAI.NumberTheory.Langlands
