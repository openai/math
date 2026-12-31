module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Exhibit
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Play
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Test

/-!
# Exhibit criterion yields quality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ED ArithmeticIntersections Arith Scope
variable [Division]
  {C : Ac.{0}} [Tensor C] {U S : Scope C}
  {k : Type} [Field k] [Algebra K0 k] {k₀ : Scalars C k}
  {R R₁ R₂ : Arith} {P : U.Paint R} {P₁ : S.Paint R₁} {P₂ : S.Paint R₂}
  {d : ℕ} {X Y : C}

  {π : Iris R} {x : Port P P₁} {y : Port P P₂}
  {F : AF R.B C} {T : Target C}

private lemma mass (x : Port P P₁)
    (h : Prints U (ink P k₀) π T F)
    {A : StampDiag d R} {D} (g : Bright (ink P k₀) A D) (n) :
    S.sys.mass ((A.post F) (tollSize d n)) = exposure A n := by
  refine ((x.j.e.mass_eq _).symm.trans (h.1 _)).trans ?_
  exact g.cap _ (g.upper.up g.zero (by rw [sub_zero]; exact toll_nonneg ..))

theorem quality [Division.Laws] [PencilExtension.{0}]
    (h : Prints U (ink P k₀) π T F)
    (pres : T.Preserves (music S k₀) S.F.toAF)
    (j : PresentsPair k₀ F x y) :
    Quality k₀ π x y := by
  intro d A A' D D' ha ha'
  obtain ⟨G, f, dg, cross, eq⟩ := h.2 ha ha'
  refine ⟨f, cross, ?_⟩
  rintro B B' V _ _ _ _ _ _ X Y q q' p p' r g mix a a' rfl rfl fa wa fa' wa'
    c c' fc wc lc sc fc' wc' lc' sc' n m hm
  obtain ⟨H, K, L, M, w, e, z, hw, he⟩ := j m hm
  have gw := hw.guides c r wc lc
  have ge := he.guides c' r wc' lc'
  obtain ⟨v, hv, west, -⟩ := hw.strip a D fa wa
  obtain ⟨v', hv', -, east⟩ := he.strip a' D' fa' wa'
  refine ⟨_, gw.sweeps ge z hw.mass he.mass,
    test_eddy mix z pres dg ha.upper ha'.upper ha.zero ha'.zero
      (west c wc sc) (east c' wc' sc') (gw.shines fc) (ge.shines fc')
      (fun W hW => (eq W hW).trans (x.j.e.mass_eq _)) ?_⟩
  rw [hv, hv', mass x h ha, mass x h ha']
  exact le_rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
