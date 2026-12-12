module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LiftedRoutes
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces

/-!
# Hyperbolic marking and monodromy
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Matrix SurfaceMetric
open scoped UpperHalfPlane

variable {T : Type} [TopologicalSpace T]

/-- Lift the markings of the whole fiber to ℍ and fix a point `start` there. -/
structure HyperbolicMarking (P : MarkedLines T) (t : T) where
  p : ℍ → P.U t
  fleet : Fleet .hyp p
  loft : MaskedCompletion P p
  start : ℍ

namespace HyperbolicMarking

variable {P : MarkedLines T} {t : T}

abbrev atMark (s : HyperbolicMarking P t) := s.loft.mark s.start

lemma exists_at {p : ℍ → P.U t} (h : Fleet .hyp p) (x : P.Y) (hx : P.base x = t) :
    ∃ s : HyperbolicMarking P t, s.atMark = x ∧ s.p = p := by
  subst t
  obtain ⟨z,hz⟩ := h.surj ⟨_, P.mem x⟩
  have hc : P.co x = (P.base x, (p z).1) := by rw [hz]; rfl
  obtain ⟨l, hl⟩ := MaskedCompletion.exists_mark (p := p) (show Continuous p from h.cover.continuous) hc
  exact ⟨⟨p,h,l,z⟩, hl, rfl⟩

variable (s : HyperbolicMarking P t)

lemma co_deck (γ : deck s.p) (z : ℍ) :
    P.co (s.loft.mark z) = P.co (s.loft.mark (γ.val z)) := by
  rw [s.loft.over, s.loft.over, deck_act γ]

variable {I : Type} [DecidableEq I] [Fintype I] (b : MarkedBlock P I)

lemma independent (γ : deck s.p) (z w : ℍ) :
    b.change _ _ (s.co_deck γ z) = b.change _ _ (s.co_deck γ w) := by
  suffices h : IsLocallyConstant (fun z => b.change _ _ (s.co_deck γ z)) from
    h.apply_eq_of_preconnectedSpace z w
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  have h := (s.loft.continuous.prodMk (s.loft.continuous.comp γ.val.continuous)).tendsto z
  filter_upwards [h.eventually (b.change_local _ _ (s.co_deck γ z))] with x hx
  exact hx (s.co_deck γ x)

def mon : deck s.p →* GL I ℤ where
  toFun γ := b.change _ _ (s.co_deck γ s.start)
  map_one' := b.change_same s.atMark
  map_mul' γ δ := by
    rw [s.independent b γ s.start (δ.val s.start)]
    exact b.change_trans _ _ _ (s.co_deck δ _) (s.co_deck γ _)

lemma mon_eq (γ : deck s.p) (z : ℍ) :
    s.mon b γ = b.change _ _ (s.co_deck γ z) :=
  s.independent b γ s.start z

end HyperbolicMarking
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
