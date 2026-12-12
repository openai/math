module

public import OAI.NumberTheory.Transcendence.Geo.SA.NashSimplex
public import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
public import OAI.NumberTheory.Transcendence.Geo.An.Smooth
public import OAI.NumberTheory.Transcendence.Lefschetz.An

/-!
# Nash test simplices for schemes

Overconvergent semialgebraic simplices give a good test for smooth
schemes. Use étale coordinates, yielding analytic charts whose
forward functions are semialgebraic from their formula via sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti
open CategoryTheory AlgebraicGeometry Analytic Geo

variable {S : Scheme.{0}}

/-- Analytifications with overconvergent semialgebraic test simplices. -/
@[implicit_reducible]
def nashAn (k : Set ℝ) (s : S.pt ℂ) : SFT S ⥤ Test where
  obj X := nashTest k (X.pt s)
  map f := Test.Pred.hom _ _ ((SFT.anFunctor s).map f).hom
    (fun _ _ h => NashSimplex.map h (SA.sft_pt f) (f.hom.regAt_an f.over))
  map_id _ := Test.Hom.ext (congrArg TopCat.Hom.hom ((SFT.anFunctor s).map_id _))
  map_comp _ _ := Test.Hom.ext (congrArg TopCat.Hom.hom ((SFT.anFunctor s).map_comp _ _))

lemma nashAn_forget (k : Set ℝ) (s : S.pt ℂ) :
    nashAn k s ⋙ Test.forget = SFT.anFunctor s := rfl

variable {s : S.pt ℂ}

lemma exists_nash_coord (k : Set ℝ) {X : Scheme.{0}}
    {π : X ⟶ S} {x : π.An s} (hx : π.SmoothAt x.val.support) :
    ∃ e : Chart (π.An s) (Cn (π.rdim x.val.support)), x ∈ e.source ∧ SA k e := by
  obtain ⟨z,hz⟩ := hx.exists_chart
  choose U h g r using fun i => X.exists_germOs_eq (z i)
  let v i := X.rawOf (U i) (g i)
  have vz : (fun i => v i x.val.support) = z := funext fun i =>
    (X.rawOf_apply _ (h i)).trans (r i)
  rw [← vz] at hz
  obtain ⟨e,xe,ev⟩ := hz.exists_anChart (x := x) v
    (fun i => X.regOn_rawOf _ _ _ (h i))
  refine ⟨e,xe,?_⟩
  rw [ev]
  unfold v
  sadef

lemma nashAn_good {k : Set ℝ} (hs : SA.Const k s) (X : SFT S) (hx : Smooth X.π) :
    ((nashAn k s).obj X).Good :=
  have := SA.an_space X.π hs
  nashTest_good k _ (fun _ => ⟨_,exists_nash_coord k (X.π.smoothAt _)⟩)

end OAI.NumberTheory.Transcendence.Betti
