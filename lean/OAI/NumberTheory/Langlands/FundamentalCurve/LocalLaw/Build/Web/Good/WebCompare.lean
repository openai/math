module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Web.Views
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Compare

/-!
# Comparison when totals interpolate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]
variable {F : Family D} {z : Vec I}

namespace Web
variable {W : Web F z} {t : Tie F z}

namespace Good

variable {a b c : ℝ} {l m r : Vec I} {X Y Z : Edges D I} {L M R : I → I → ℝ}
  (g : W.Good)
  (A : W.View t a l X L)
  (B : W.View t b m Y M)
  (C : W.View t c r Z R)
  (q : Fraction) (e : b = (1-q.val)*a + q.val*c)
include g A B C e

theorem bill_roof (p) :
    (1-q.val)*bill l X p + q.val*bill r Z p ≤ bill m Y p := by
  obtain ⟨s,al,bl,cl⟩ := ((A.tail p).and ((B.tail p).and (C.tail p))).exists
  rw [← al,← bl,← cl]
  exact g.roof t p s q A.pos C.pos B.pos e

theorem contact :
    Face (fun p => bill m Y p = (1-q.val)*bill l X p + q.val*bill r Z p) := by
  intro p s u h
  dsimp only
  rw [A.add g h, B.add g h, C.add g h]
  constructor
  · intro k
    constructor <;> linarith only [k,g.bill_roof A B C q e p,g.bill_roof A B C q e s]
  · rintro ⟨k,n⟩
    rw [k,n]
    ring

theorem compare {J : Set ℝ} (hJ : 0 ∈ J)
    (prices : ∀ i j, i ≠ j → ∀ u ∈ J, plusPrice m M i j u =
      (1-q.val)*plusPrice l L i j u + q.val*plusPrice r R i j u) :
    X.Comparison Y Z q.val (fun _ _ _ => NTest (time ⁻¹' J)) := by
  refine Build.compare (g.chord t q A.pos C.pos B.pos e) W.A g.stationary
    A.displays B.displays C.displays ?_
  intro _ i j f d h
  have k := h.mono (subset_univ _)
  rw [Signed,allowed_eq t.pp.ne',allowed_eq t.pp.ne',allowed_eq t.pp.ne']
  refine ⟨k,k,k,.inr ?_⟩
  let p := Label.edge i j d f k
  have s : bill m Y p = (1-q.val)*bill l X p + q.val*bill r Z p := by
    refine (g.contact A B C q e).induct F t.pp hJ ?_ (p := p) d h.support
    intro p' u w hu b
    rw [A.slab_bill g b,B.slab_bill g b,C.slab_bill g b,prices _ _ b.dist u hu]
    ring
  have pd : p.i ≠ p.j := d
  simp only [bill,value_edge _ _ pd] at s
  exact s.le

end Good
end Web
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
