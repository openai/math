module

public import OAI.NumberTheory.Langlands.JetCriterion
public import OAI.NumberTheory.Langlands.Unary

/-!
# Unary infrastructure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open FundamentalCurve Shadow Forms Pairing

variable {k : Type} [Field k] {K : Kit k} {n : ℕ}

variable [Points k]
variable (W : Wires K.arena k) (e : K.g.Wire ≃ W.Live)
  (F : W.Frame (K.g.model.relabel e))

/-- Pair of strict units on disjoint words are separated. -/
def StrictApart : Prop :=
  ∀ {I J} {x y : K.Rˣ}, Disjoint I J →
    x.val ∈ K.g.model.onWord I → y.val ∈ K.g.model.onWord J →
    K.s.Strict x.val → K.s.Strict (x⁻¹).val → K.s.Strict y.val → K.s.Strict (y⁻¹).val →
    F.Apart K.s x y

omit [Points k] in
private theorem unary_sep (v : K.Valid) (apart : StrictApart W e F) :
    (unary K W e F).Separates := by
  rintro I J x y h ⟨_, hx, ex⟩ ⟨_, _, ex'⟩ ⟨_, hy, ey⟩ ⟨_, _, ey'⟩
  apply apart h
  · rw [← ex]; exact (K.g.stage _).valid hx 1
  · rw [← ey]; exact (K.g.stage _).valid hy 1
  · rw [← ex]; exact strict v ..
  · rw [← ex']; exact strict v ..
  · rw [← ey]; exact strict v ..
  · rw [← ey']; exact strict v ..

theorem has_one [Points.HeightAPI k] [Criterion] {m : Metering K} (a : m.Anchors)
    (mean : K.s.MeanBound) (syl : K.s.Sylvester)
    (law : W.Laws) (good : F.Good K.s) (stable : F.screen.Stable)
    (ker : W.KerSplit) (heat : F.Heats K.s) (apart : StrictApart W e F) :
    Has m 1 := by
  let X := unary K W e F
  have h : X.Law := unary_law a.valid.toValid law good a.valid.regular a.valid.total
  let C : X.Colors := ⟨fun _ => X.s⟩
  have colors : C.Valid := {
    play _ := h.play
    regular _ := h.regular
    carries _ := h.carries
    rat _ := id
    total _ := by simp [C]
    axis i j _ _ := by rw [ite_eq_left (Subsingleton.elim i j)]; rfl
  }
  have s : Scaffold C :=
    ⟨h, colors, stable, ker, syl, heat, unary_sep W e F a.valid.toValid apart,
      fun i => ⟨unaryFace _ _ _ _ i⟩⟩
  refine ⟨X, (Criterion.infra a mean s ?_).1⟩
  intro t
  exact absurd (Subsingleton.elim t.i t.j) t.p.lt.ne

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
