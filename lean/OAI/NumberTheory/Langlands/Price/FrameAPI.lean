module

public import OAI.NumberTheory.Langlands.Price.Lift.FrameDef
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.Underlying

/-!
# Complementary frames: statement

In the functoriality assertion we require the functor between *outputs*
to be enhanced, to apply phase comparison. No such requirement on the
inputs.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open DG CategoryTheory

class FrameAPI : Prop where
  isFrame {C D} (T : Lift C D) : T.IsFrame T.frame
  varies {C D} {S : Type} [TopologicalSpace S] {s : Set S}
    {p : S → Lift C D} {z : S → ℂ} :
    Lift.VariesOn p s → ContinuousOn z s → Set.MapsTo z s uhp →
    Lift.VariesOn (fun x => (p x).frame (z x)) s
  respects {C C'} {D D' : DGCat.{0}} [Stable D] [Stable D']
    {T : Lift C D.triCat} {U : Lift C' D'.triCat}
    {f : C ⥤ C'} (g : Enh D D') {z : ℂ} :
    T.Respects U f g.h → z ∈ uhp → (T.frame z).Respects (U.frame z) f g.h

namespace Lift

variable [FrameAPI] {C D} (T : Lift C D)

lemma variesOn_frame : VariesOn T.frame uhp := (FrameAPI.isFrame T).variesOn

lemma frame_lin {z} (hz : z ∈ uhp) : (T.frame z).lin = T.frameLin z :=
  (FrameAPI.isFrame T).lin hz

lemma frame_I : T.frame Complex.I = T := (FrameAPI.isFrame T).at_I

end Lift
end OAI.NumberTheory.Langlands.Price
