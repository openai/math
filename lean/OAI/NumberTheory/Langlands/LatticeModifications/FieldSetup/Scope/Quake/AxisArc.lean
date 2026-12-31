module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeScene
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FlatArc

/-! # Flat arcs on both sides of an Axis lift -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

open AlgebraicGeometry.Langlands

open Wall Wall.Scene

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {q : l.Quake} {r : S.Reading} {m u : ℝ}

/-- Perfect spectral oscillator as an arena. -/
abbrev arena (Q : Osc l.field) : Arena p where
  B := Q.B
  char := inferInstanceAs (CharP Q.B l.ground.p)
  perf := Q.perf
  incl := Q.incl.ball
  bound := Q.incl.depthBound

abbrev point {Q : Osc l.field} (x : Osc.Hom Q l.field.osc) : (arena Q).Point where
  eval := x.ball
  bound := x.depthBound
  comp := congrArg Osc.Hom.ball x.comp_incl

lemma Varies.tune {Q : Osc l.field} {path : (arena Q).Point → q.Pair} {y}
    (h : q.Varies path y u) :
    ∃ v, u < v ∧ ∀ s (hs : Neutral l.perm (q.profile s).word),
      ∃ f : (q.scene s hs).Framed, ∃ g : (q.scene s hs).Tune Q,
        f.strings () = y.string s ∧
        Tune.Near (.const v) (.const _ f) g ∧
        ∀ x, (g.map x).toFramed.strings () = (path (point x)).string s := by
  obtain ⟨_,v,hv,h⟩ := h
  refine ⟨v,hv,fun s hs => ?_⟩
  obtain ⟨f,g,e,b,k⟩ := h s
  exact ⟨fun _ => f,fun _ => g,e,Tune.near_iff.mpr (fun _ => b), fun x => k (point x)⟩

variable {A : Type} [NormedCommRing A] [NormedAlgebra (Grain p) A]
  [IsUltrametricDist A] [CompleteSpace A] [Affinoid (Grain p) A] [Nontrivial A]

/-- Flat arcs through a point of the chart with prescribed digit steps.
The path at classical points is common to the two sides; each neutral
side has a lift to a family varying uniformly more deeply than u. -/
theorem Chart.arc {W : q.Cell r m} (h : Chart W u) (hu : 0 ≤ u) {y : q.Pair}
    (hy : y ∈ W.x.shell W.lo) (δ : S.clock.Osc → Ban (Grain p) A) (hδ : ∀ i, ‖δ i‖ ≤ 1) :
    ∃ path : (A →ₐ[Grain p] Grain p) → q.Pair,
      (∀ x, (path x).label = y.label) ∧
      (∀ x, path x ∈ W.step y (fun i => Ban.eval x (δ i))) ∧
      (∀ x, (∀ i, Ban.eval x (δ i) = 0) → path x = y) ∧
      ∃ v, u < v ∧ ∀ s (hs : Neutral l.perm (q.profile s).word),
        ∃ f : (q.scene s hs).Framed, ∃ a : (q.scene s hs).FlatArc A,
          f.strings () = y.string s ∧
          Tune.Near (.const v) (.const _ f) a.tune ∧
          ∀ x, a.strings x () = (path x).string s := by
  obtain ⟨path,hv,hstep,hzero⟩ := h.lift hy (arena (l.field.perf A)) (fun i => ⟨δ i,hδ i⟩)
  obtain ⟨v,d,H⟩ := hv.tune
  refine ⟨fun x => path (point (l.field.eval x)),fun _ => hv.1 _,fun _ => hstep _,
    fun _ e => hzero _ (fun i => Subtype.ext (e i)),v,d,fun s hs => ?_⟩
  obtain ⟨f,g,e,b,hg⟩ := H s hs
  exact ⟨f,⟨g,v,hu.trans_lt d,f,b.symm⟩,e,b,fun x => hg (l.field.eval x)⟩
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
