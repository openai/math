module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Defect

/-!
# StateSpace defect auxiliary assertions (*Arithmetic estimates* L10454+)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

open scoped ENNReal

class DefectExtra : Prop where
  Ds_le_liminf [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {s : ℝ} (hs : 0 ≤ s) {α : Type} {l : Filter α}
      {B : α → DigitBand ι} (b : Tendsto B l atTop)
      {u v : ∀ i, A (Labels (B i))} {x y : StateSpace A t ι}
      (hu : Tendsto (fun i => AmbientSpace.embed t (u i)) l (𝓝 x.val))
      (hv : Tendsto (fun i => AmbientSpace.embed t (v i)) l (𝓝 y.val))
      (cu : ∀ᶠ i in l, Arena.Caps t.l t.u (u i))
      (cv : ∀ᶠ i in l, Arena.Caps t.l t.u (v i)) :
    x.Ds s y ≤ liminf (fun i => ENNReal.ofReal (Arena.D (A.shift (u i) (-s)) (v i))) l
  finite_antitone [Digit] {A : Arena} {X : Type} [AddCommGroup X] {t : Therm}
      {x y : A X} (hx : Arena.Caps t.l t.u x) (hy : Arena.Caps t.l t.u y) :
    Antitone (fun s => Arena.D (A.shift x (-s)) y)

export DefectExtra (Ds_le_liminf finite_antitone)
end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
