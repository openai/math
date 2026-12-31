module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Folio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Ready.ChartReady
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Relax
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Cut.DoubleDescent
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FracRestrict

/-! # Descent on game sites -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k] {n : ℕ} {K : Kit k} {m : Metering K}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]

omit [Points k] in
lemma base_unop {X Y : D.Test} (f : X ⟶ Y) :
    (baseMap f).unop = CommAlgCat.ofHom (coeff (baseMap f)) := rfl

theorem Matches.self {U : Setup D P} {X : D.Test} {F : Panel K (K.ord n) X.base.unop}
    {Q x} (hx : Matches U X F m Q x)
    (r : Rated U X F m) (f : X ⟶ X)
    (c : F.Carries F m m (K.route (𝟙 _)) (baseMap f).unop) :
    rsec Q f x = x :=
  (hx _ _ _ r f (𝟙 _) c (by rw [baseMap_id]; exact F.carries_id m)).trans (rsec_id ..)

namespace Folio

omit [Points k] in
lemma reflex (U : Setup D P) [U.Good] :
    U.Compare U (.id _) LinearMap.id where
  mapping X := (U.dec X).hom_id
  ord :=
    { mono := monotone_id
      transports := fun s => ⟨s,id,le_rfl,fun hp => by
        rw [Frac.restrict_id]
        exact Orders.Law.enlarge le_rfl hp⟩ }

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]
  [NeZero n] [CanRate k] (e : m.Enabled)

include e

theorem stack {U : Setup (K.g.stack (K.ord n).c) P} [U.Good]
    (h : Ready U (K.g.origin _) (K.full (K.ord n))) (br : U.ord.Brackets) :
    Folio U U (.id _) (K.g.origin _) (K.full (K.ord n)) m := by
  have r := CanRate.rated br e h
  have chart := (K.g.stage (K.ord n).c).recordChart.rowChart
  have p := Page.mk inferInstance e.valid r chart.reaches
  refine ⟨p,p,reflex U,?_⟩
  intro Q _ x hx
  change Matches U (K.g.origin _) _ _ Q x at hx
  change Descends Q x
  apply chart.descends_iff.mpr
  intro i
  apply hx.self r
  rw [Record.Chart.base_step]
  exact e.row _ _

theorem curve {U : Setup ((K.g.curve false).pow n) P}
    {U' : Setup ((K.g.curve true).pow n) P} [U.Good] [U'.Good]
    [(K.g.curve false).TubeLaw] (hp : K.g.Playable)
    (cmp : U.Compare U' (K.g.relaxStage true _) LinearMap.id)
    (h : Ready U (K.g.board false true _) (K.full (K.ord n))) (br : U.ord.Brackets)
    (h' : Ready U' (K.g.board true true _) (K.full (K.ord n))) (br' : U'.ord.Brackets)
    (cutoff : ∀ (b : Bunch K.G.Z n) (Q : K.g.Cut b.c), Q.ker = K.g.clusterIdeal b →
      ∃ x, K.Cutoff b x ∧ ∀ j, U.ord.Denom Q.hub (Q.val (x j))) :
    Folio U U' (K.g.relaxStage true _) (K.g.board true true _) (K.full (K.ord n)) m := by
  have r := CanRate.rated br e h
  have r' := CanRate.rated br' e h'
  refine ⟨⟨inferInstance,e.valid,r,fun _ => ⟨K.g.hit _⟩⟩,
    ⟨inferInstance,e.valid,r',fun _ => ⟨K.g.hit _⟩⟩,cmp,?_⟩
  intro S he x hx
  change Matches U (K.g.board false true _) _ _ S x at hx
  let b := Bunch.double K.G.Z n
  obtain ⟨Q,hQ,F,hF⟩ := Ready.cut_panel (K := K) b
  have rt := CanRate.rated br e (h.hub b Q hQ F hF (cutoff b Q hQ))
  refine Q.descends_double hQ hp he (fun i => hx.self r _ ?_) (K.g.plan _) (K.g.plan _) ?_
  · rw [base_unop,K.g.coeff_boardRow]
    exact e.row _ _
  · have c {pos : Fin n → Fin b.c.n} (hw : ∀ i, b.idx (pos i) = i)
        (p : K.g.Plan (b.column pos)) :
        (K.full (K.ord n)).Carries F m m (K.route (𝟙 _))
          (baseMap (Q.spoke hQ hw p)).unop := by
      rw [base_unop,Q.coeff_spoke, ← hF]
      exact e.column F hw p
    exact hx b Q.hub F rt _ _ (c ..) (c ..)

end Folio
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
