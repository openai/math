module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree

/-!
# Saturated monomorphisms and degree along arrows
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {X Y Z : R.C} {f : Mor X Y} {g : Mor Y Z}

theorem ShortExactA.satMono [IsBundle Z] (h : ShortExactA f g) : f.SatMono := by
  refine ⟨h.monic, ?_⟩
  rw [h.exact.range]
  exact R.isBundle_quot_ker _

theorem Sb.satMono_incl (U : Sb X) (h : IsBundle U.quot) : U.incl.SatMono :=
  U.short.satMono

theorem ArithmeticIntersections.Arith.isBundle_quot_iff (U : Sb X) :
    IsBundle U.quot ↔ ∀ V : Sb X, R.η.sub V ≤ R.η.sub U → V ≤ U := by
  refine ⟨fun h V => (R.le_closed_iff V U h).mpr, fun h => ?_⟩
  apply R.isBundle_of_sub
  intro W hw
  rw [← le_bot_iff, ← U.proj_epic.pull_le_pull, Mor.pull_bot, Sb.ker_proj]
  apply h
  rw [R.exact.sub_pull, hw, Mor.pull_bot, ← R.exact.sub_ker, Sb.ker_proj]

theorem Mor.IsIso.satMono (h : f.IsIso) : f.SatMono := by
  refine ⟨h.monic, ?_⟩
  rw [h.epic.range, isBundle_quot_iff]
  exact fun _ _ => le_top

namespace Mor.SatMono

theorem of_seq (h : (f ≫ₐ g).SatMono) (hg : g.Monic) : f.SatMono := by
  refine ⟨h.monic.of_seq, ?_⟩
  rw [← hg.pull_push f.range, ← Mor.range_seq]
  exact R.isBundle_quot_pull _ _ h.bundle

theorem push (h : f.SatMono) (U : Sb X) (hu : IsBundle U.quot) :
    IsBundle (f.push U).quot := by
  rw [isBundle_quot_iff]
  intro V hV
  have le : V ≤ f.range := (isBundle_quot_iff _).mp h.bundle _ <|
    hV.trans (R.η.sub_mono (f.push_le_range U))
  have le' : f.pull V ≤ U := by
    apply (isBundle_quot_iff _).mp hu
    rw [R.exact.sub_pull, ← h.monic.pull_push U, R.exact.sub_pull]
    exact (R.η.map f).pull_mono hV
  simpa only [Mor.push_pull, inf_eq_left.mpr le] using f.push_mono le'

theorem seq (hf : f.SatMono) (hg : g.SatMono) : (f ≫ₐ g).SatMono := by
  refine ⟨hf.monic.seq hg.monic, ?_⟩
  rw [Mor.range_seq]
  exact hg.push _ hf.bundle

theorem whiskerLeft (hf : f.SatMono) (Z : R.C) [IsBundle Z] :
    (Z ◁ₐ f).SatMono := by
  have hb := hf.bundle
  have : IsBundle ((tLeft Z).obj f.range.quot) :=
    inferInstanceAs (IsBundle (Z ⊗ₒ f.range.quot))
  exact ((R.exact_left Z) ⟨hf.monic, f.exact_range, f.range.proj_epic⟩).satMono

theorem whiskerRight (hf : f.SatMono) (Z : R.C) [IsBundle Z] :
    (f ▷ₐ Z).SatMono := by
  have hb := hf.bundle
  have : IsBundle ((tRight Z).obj f.range.quot) :=
    inferInstanceAs (IsBundle (f.range.quot ⊗ₒ Z))
  exact ((R.exact_right Z) ⟨hf.monic, f.exact_range, f.range.proj_epic⟩).satMono

end Mor.SatMono

namespace ArithmeticIntersections.Arith.Bundle

variable (A B : R.Bundle) {g : Mor A.obj B.obj}

theorem rational_pull_iff_generic (hg : (A.map B g).Epic) (V : B.Cut) :
    A.Rational ((A.map B g).pull V) ↔ B.Rational V := by
  refine ⟨fun h => ?_, fun h => h.pull _ _⟩
  simpa only [hg.push_pull] using h.push B g

theorem Rational.isSat_push {A : R.Bundle} {U : A.Cut} (h : A.Rational U)
    (B : R.Bundle) {g : Mor A.obj B.obj} (hg : g.SatMono) :
    B.IsSat ((A.map B g).push U) (g.push (A.sat U)) :=
  ⟨by rw [A.fiber_push B, h.fiber_sat], hg.push _ h.isSat.2⟩

theorem d_push_sat (hg : g.SatMono) (U : A.Cut) :
    B.d ((A.map B g).push U) = A.d U :=
  A.d_push B hg U

theorem d_pull_epi (hg : g.Epic) (V : B.Cut) :
    A.d ((A.map B g).pull V) = A.d (A.map B g).ker + B.d V :=
  A.d_pull B hg V

end ArithmeticIntersections.Arith.Bundle
end OAI.NumberTheory.Langlands
