module

public import OAI.NumberTheory.Langlands.Recording.Console.Plug
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! Sequential plugging. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {A B D W V : Room I C}

namespace Plug

def thenPlug (p : Plug A W B) (q : Plug B V D) : Plug A (join W V) D where
  left i := (q.left i).trans (((p.left i).tensor (.refl _)).trans (tAssoc ..))
  right i := (q.right i).trans (((p.right i).tensor (.refl _)).trans (tAssoc ..))

theorem patch_patch {A' B' D'} (p : Plug A W B) (q : Plug B V D)
    (p' : Plug A' W B') (q' : Plug B' V D') (f : A.Arr A') :
    q.patch q' (p.patch p' f) = (p.thenPlug q).patch (p'.thenPlug q') f := by
  funext i j
  unfold patch send fuse pair Room.id Room.Boost.pairIso boost thenPlug tInterchange
  dsimp only
  strings

theorem patch_zero (p : Plug A W B) {A' B'} (p' : Plug A' W B') : p.patch p' 0 = 0 :=
  map_zero (AddMonoidHom.mk' _ (p.patch_add p'))

theorem patch_sub (p : Plug A W B) {A' B'} (p' : Plug A' W B') (f g) :
    p.patch p' (f-g) = p.patch p' f - p.patch p' g :=
  map_sub (AddMonoidHom.mk' _ (p.patch_add p')) f g

end Plug

variable [Abel C] [Measured C] [TensorMeasured C]

theorem join_pos (h : A.Pos) (k : W.Pos) : (join A W).Pos := (Plug.cast A W).pos h k

theorem blank_pos : (blank I C).Pos := by simp [Room.Pos,blank]

end OAI.NumberTheory.Langlands.Recording.Console
