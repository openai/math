module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.SceneMaps

/-!
# Comparison and autoequivalence certificates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
    {L M : T.Level} {a b : Mode} {S : Scene x L a} {U : Scene y M b}


namespace Scene

/-- Across any two lifts of the same move, including composites
(by `Tracks.seq`): a unique comparison. -/
theorem Tracks.compare {m : Move T x y} {hl : L ≤ M} {ha : a ≤ b}
    {f g : BasedTMap S.F U.F} (hf : S.Tracks U hl ha m f)
    (hg : S.Tracks U hl ha m g) (hr : S.Rigid) :
    Nonempty (f.Iso g) ∧ Subsingleton (f.Iso g) :=
  hr _ _ (fun _ p => U.see_injective ((hf.cut p).trans (hg.cut p).symm))
    (fun i => (hf.line i).trans (hg.line i).symm)

/-- For lifts over inverse motion the comparisons
give the autoequivalence witness (both orders). -/
theorem Tracks.motion_inverse {u v : I → T.Z} {f g : BasedTMap S.F S.F}
    (hf : S.Tracks S le_rfl le_rfl (.motion u) f)
    (hg : S.Tracks S le_rfl le_rfl (.motion v) g) (hr : S.Rigid)
    (hu : u * v = 1) :
    Nonempty ((f.seq g).Iso (.id S.F)) := by
  refine ((hf.seq hg).compare ?_ hr).1
  rw [show (Move.motion (x := x) u).seq (.motion v) = .id from Move.ext rfl hu]
  exact S.tracks_id
end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
