module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Keys
public import OAI.NumberTheory.Langlands.LatticeModifications.BSSpace

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space

variable {k : Type} [Field k] {n : ℕ}

open Rialto FlagB
local notation "W" => warpBundle k n

def Keyboard.pull {X Y : Space k} {ι : Type} {M : QC Y}
    (K : Keyboard ι M) (f : X ⟶ Y) : Keyboard ι ((QC.pull f).obj M) where
  high x := K.high (f.app x)
  low x := K.low (f.app x)
  fret x := K.fret _
  natural φ _ _ h := K.natural φ (by rw [← f.naturality,h])

def flagKey {m : ℕ} (w : Fin m → ℕ) (i : Fin m) :
    Keyboard (Fin n) (Gr W w i) where
  high x := x.2.F i.castSucc
  low x := x.2.F i.succ
  fret x := {
    play := (q W w i).appL x
    quiet := fun u hu => (exact_step_q W w i x u).mpr ⟨⟨u,hu⟩,rfl⟩
    full := surjective_q W w i x }
  natural φ _ _ h u _ e := ((q W w i).naturality φ h u).symm.trans
    (congrArg _ (Subtype.ext e))

def grassKey : Keyboard (Fin n) (Grass.Q W 1) where
  high _ := ⊤
  low x := x.pt.kernel
  fret x := {
    play := (Grass.q W 1).appL x ∘ₗ Submodule.subtype _
    quiet := fun _ hu => Submodule.Quotient.mk_eq_zero _ |>.mpr hu
    full := (Grass.surjective_q_app x).comp (fun v => ⟨⟨v,trivial⟩,rfl⟩) }
  natural φ _ _ h u _ e := ((Grass.q W 1).naturality φ h u.val).symm.trans (congrArg _ e)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
