module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ratios.Geometry
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointRestrict
import OAI.NumberTheory.Langlands.FundamentalCurve.Ratios.Lex
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Persistence of lex winners

A shortcut strengthening Paper 2 fc:orb:lifting after the ratios theorem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ratios

open ArithmeticIntersections Arith Point Set
open scoped Ac

variable [HavePointCore] {R S : Arith} (F : TFun R.C S.C)
    (rk : ∀ X, S.rk (F X) = R.rk X)
    (deg : ∀ X, S.deg (F X) = R.deg X)

include rk deg

private theorem ratio_maps : D R ⊆ (· ∘ F) '' D S := by
  have h : Continuous (fun b : S.C → ℝ => b ∘ F) :=
    continuous_pi fun X => _root_.continuous_apply (F X)
  refine ratioSet_subset (((HavePointCore.compact_ratioSet (degree S)).image h).isClosed) ?_
  intro N _ hp
  have : IsTorsion (F N) := by rw [← rk_eq_zero, rk, rk_eq_zero]; infer_instance
  refine ⟨_, ratio_mem S.deg (F N) (by rwa [deg]), ?_⟩
  funext X
  beta_reduce
  rw [Function.comp_apply, ratio, ratio, S.deg_iso (F.mul N X), deg, deg]

/-- Any right exact tensor functor preserving bundles, rank and degree.
Lift a nongeneric point to a winner upstairs, by extending lex priority. -/
theorem lifting (g : HasNongeneric R → Geometry R) (h : IsPointMap F) (x : Point R) :
    ∃ y : Point S, precomp h y = x ∧ (¬ x.IsGeneric → Wins (D S) y.coord) := by
  by_cases hx : x.IsGeneric
  · exact ⟨generic S, Point.ext fun X => (rk X).trans (hx X).symm,
      fun h => (h hx).elim⟩
  have win (z : Point R) (hz : ¬ z.IsGeneric) : Wins (D R) z.coord :=
    ((g ⟨x,hx⟩).wins_iff _).mpr ⟨z,hz,rfl⟩
  obtain ⟨P,hP⟩ := win x hx
  obtain ⟨b,hb,e⟩ := ratio_maps F rk deg hP.1
  obtain ⟨a,p,w,ahead⟩ := lex_extend (degree S) ⟨_,hb⟩ (F ∘ P.obj)
  obtain ⟨y,rfl⟩ := HavePointCore.peak (degree S) p
  refine ⟨y, ?_, fun _ => w⟩
  let z := precomp h y
  have zx : Ahead P.obj z.coord x.coord := e ▸ ahead b hb
  have xz : Ahead P.obj x.coord z.coord := by
    by_cases hz : z.IsGeneric
    · exact fun i _ => le_trans (hz _).le (x.generic_le _)
    obtain ⟨_,h⟩ := win z hz
    exact hP.2 _ h.1
  have cp (i : P.ι) : z (P.obj i) = x (P.obj i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih => exact le_antisymm (xz i fun j hj => (ih j hj).symm) (zx i ih)
  show z = x
  apply Point.ext
  intro X
  obtain ⟨i,⟨j⟩⟩ := P.covers X
  rw [z.iso j, x.iso j, cp]

end OAI.NumberTheory.Langlands.FundamentalCurve.Ratios
