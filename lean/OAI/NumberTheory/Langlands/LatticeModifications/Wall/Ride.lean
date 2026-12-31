module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Festival
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Train
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Cross
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

/-!
# Changing the creating polynomial of a flare
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Filter

variable {R : Roster} {S : Shape R}
  {C : Type*} [CommRing C] [Algebra ℚ C] {x : S.Panel → C}

namespace Shape.Flare

def ride (f : S.Flare) (p : Regalia S.Panel) : S.Flare := {f with maker := p}

/-- All horizontal relations witnessed at x earnable on the depth branch. -/
def Mount (f : S.Flare) (x : S.Panel → C) : Prop :=
  ∀ (A : Ordnance S), A.Usable → A.Epoch → ∀ {σ : Type} [Finite σ]
    (d : Dial S σ), d.Valid → ∀ (c : f.Seal A.D) u, d.Lifts u →
    ∀ U, A.D.Coin U → ∀ n, ∀ p : MvPolynomial S.Panel ℚ,
    MvPolynomial.aeval x p = 0 → ∀ᶠ X : A.Rig in atTop,
      let Q := (A.alcove d).q X
      ∀ v, f.Prices c n U X (Q.costs.eCost v) →
        Q.desk.ZeroOn [v]
          (MvPolynomial.aeval (fun i => Q.desk.deriv (Q.hor (u i))) p)

end Shape.Flare

namespace Ordnance.Award

variable {σ : Type} [Finite σ] {A : Ordnance S} {d : Dial S σ}
  {g : A.Award d} {p q : Regalia S.Panel} {u : S.Panel → σ → ℝ}

private lemma Star.cross (h : g.Star p u)
    (r : g.Q.desk.Cross p q (fun i => g.Q.desk.deriv (g.Q.hor (u i))) g.v) :
    g.Star q u where
  win := by
    intro d b i
    refine (h.win i).trans ?_
    rw [Counter.npoly_zero,Counter.npoly_zero]
    exact (r.front 0).cons _
  other := by
    intro d b i
    refine (h.other i).trans ?_
    rw [Counter.npoly_zero,Counter.npoly_zero]
    exact (r.back.cons _).cons _

end Ordnance.Award

namespace Shape.Flare

variable
  [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)] [Orientation R.k]
  [MarkActionLaws R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [TileOrientation R.p R.k R.n R.E] [WTProgram R] [ChartChow R.k]
  {f : S.Flare} {p : Regalia S.Panel}

omit [ChartChow R.k] in
lemma Amber.ride (h : f.Amber) (r : f.Mount x)
    (e : f.maker.train x = p.train x) : (f.ride p).Amber where
  fret := h.fret
  makes A _ _ d c U a d' u u' Z coin s n := by
    let J := (f.maker.bridge p).support
    have h₁ := h.makes A d c U a d' u u' Z coin s n
    have h₂ := (eventually_all_finset J).mpr fun j _ =>
      r A U a d d' c u u' Z coin n _ (Regalia.bridge_coeff e j)
    filter_upwards [h₁,h₂] with X h earn
    obtain ⟨v,w,b,y,g,price,ok⟩ := h
    exact ⟨v,w,b,y,g.cross (fun j hj => earn j hj v price),price,ok⟩

lemma Festival.ride {r : Reservoir} (h : f.Festival r)
    (m : f.Mount x) (e : f.maker.train x = p.train x)
    (H : p.Homog f.m) (M : p.Monic f.m) : (f.ride p).Festival r where
  tour := {h.tour with makerH := H, makerM := M}
  jets := h.jets
  ready := h.ready
  amber := h.amber.ride m e
  weave_homog := h.weave_homog
  blue := h.blue

end Shape.Flare
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
