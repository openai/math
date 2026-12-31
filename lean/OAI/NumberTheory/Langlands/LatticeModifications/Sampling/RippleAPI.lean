module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Ripple

/-! # Limit curvature transfer with barrier-infimum recovery -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Wall Scene Set

universe v

class RippleAPI : Prop where
  ballot {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
      {C : Scene S F} {V : C.Strings → ℝ} (hV : C.Legible V)
      (x : C.Strings) {s} (hs : 0 < s) (sv : VG F.K s) :
    C.Booklet (C.ball x s) V
  wavy {I : Type v} {U : UFrame I} {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
      {C : Scene S F} {c : I → Scene S F} {b M : ℝ} {w : S.Panel → ℝ}
      {u : ∀ i, (c i).Strings → ℝ} {trace : Set C.Strings}
      (h : C.Ripple U c b M w u trace) :
    C.Wavy b w (C.rise U c trace u)
  booklet {I : Type v} {U : UFrame I} {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
      {C : Scene S F} {c : I → Scene S F} {b M : ℝ} {w : S.Panel → ℝ}
      {u : ∀ i, (c i).Strings → ℝ} {trace : Set C.Strings}
      (h : C.Ripple U c b M w u trace)
      {B : Set C.Strings} {s : ℝ} (hs : 0 < s)
      (hsat : ∀ x ∈ B, C.ball x s ⊆ B)
      (hB : B ⊆ trace) {V V'}
      (hb : C.Booklet B V) (ht : (C.drift U c).Traces B V V') :
    InfTracks U (C.rise U c trace u) V B u V' (fun i => ⋃ x ∈ B, C.crossBall (c i) x s)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
