module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Market
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Trip.Convex

/-!
# Score interpolation on a chord
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type}

section
open UL

variable {N : Type} {u : Ultrafilter N} {L : N → Type}
  [∀ n, Lattice (L n)] [∀ n, Ranked (L n)] [∀ n, Window (L n)]
  {l m r : ∀ n, L n} {t : Fraction}
  {X Y Z : Edges D I} {x y z : Vec I}

/-- Comparison domain criterion. -/
def Signed (t : Fraction) (X Y Z : Edges D I) (x y z : Vec I)
    (s : ℝ) (i j : I) (f : D → ℝ) : Prop :=
  NTest (allowed (x i) (x j)) f ∧ NTest (allowed (y i) (y j)) f ∧
  NTest (allowed (z i) (z j)) f ∧
  (s ≤ 0 ∨ Y.mean.expect (Y.score i j f) ≤
    (1-t.val)*X.mean.expect (X.score i j f) + t.val*Z.mean.expect (Z.score i j f))

theorem compare (k : Chord u t l m r)
    (A : ∀ n, Label D I → Clip (L n)) (st : ∀ n p, (A n p).Stationary)
    (hx : Displays (base u l) (fun p => clip u l fun n => A n p) x X)
    (hy : Displays (base u m) (fun p => clip u m fun n => A n p) y Y)
    (hz : Displays (base u r) (fun p => clip u r fun n => A n p) z Z)
    {P : ℝ → I → I → (D → ℝ) → Prop}
    (h : ∀ s i j f, i ≠ j → P s i j f → Signed t X Y Z x y z s i j f) :
    X.Comparison Y Z t P := by
  obtain ⟨C₁,r₁⟩ := hx
  obtain ⟨C₂,r₂⟩ := hy
  obtain ⟨C₃,r₃⟩ := hz
  let T : Trip u t l m r X.mean Y.mean Z.mean := ⟨k,C₁,C₂,C₃⟩
  apply T.comparison
  rintro _ _ _ ⟨s,i,j,f,d,v⟩ c hc
  obtain ⟨a,b,g,e⟩ := h s i j f d v
  rw [smul_smul,smul_smul,smul_smul]
  apply T.adds_scaled _ _ (e.imp_left (mul_nonpos_of_nonneg_of_nonpos hc))
  intro w hw
  have x₁ := r₁ _ ((onEdge d a).property.dose w)
  have x₂ := r₂ _ ((onEdge d b).property.dose w)
  have x₃ := r₃ _ ((onEdge d g).property.dose w)
  rw [dose_value hw,value_edge] at x₁ x₂ x₃
  · exact ⟨_,fun n => st n _,x₁,x₂,x₃⟩
  all_goals exact d

end

variable [Fintype I] {F : Family D}
  {X Y Z : Edges D I} {x y z : Vec I}

theorem Market.comparison (t : Fraction)
    (a : Market F x X) (b : Market F y Y) (c : Market F z Z)
    (k : ∀ i, y i = (1-t.val)*x i+t.val*z i) :
    X.Comparison Y Z t (scoreRule x y z t) := by
  refine Build.compare (UL.Chord.of_eq (fun w => F.blend_cost w t k))
    F.act F.stationary
    (a.displays (F.listing _ x _ wide))
    (b.displays (F.listing _ y _ wide))
    (c.displays (F.listing _ z _ wide)) ?_
  rintro s i j f d ⟨l,m,r,e⟩
  refine ⟨l,m,r,e.imp_right (fun h => ?_)⟩
  have u := a.probe_avg ⟨_,_,_,d,l⟩
  have v := b.probe_avg ⟨_,_,_,d,m⟩
  have w := c.probe_avg ⟨_,_,_,d,r⟩
  dsimp [Edges.read] at u v w
  rw [u,v,w,h]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
