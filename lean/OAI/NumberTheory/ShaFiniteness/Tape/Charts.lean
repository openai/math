module

public import OAI.NumberTheory.ShaFiniteness.Tape.Kit

/-!
# Required properties of the vertical tower construction
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Square.Patch

variable {D : Script} {S : Square D}

structure Charts (P : S.Patch) where
  put_mem (v w x) : P.put v w x ∈ (P.vert v).suf 0
  proj (v d) : (S.V d).obj ⟶ₒ (P.vert v).bar 0 d
  surj (v d) : Function.Surjective (proj v d)
  ker (v d) : (proj v d).ker = (S.spot v.2 d).ker
  see (v d w x) : (P.vert v).see 0 d ⟨P.put v w x,put_mem ..⟩ =
    proj v d (S.low v.1 d w x)
  roll (v) {d} (hd : 0 ≤ d) {w w'} (hw : w + d ≤ w') (x) :
    P.put v w' (S.send (D.pow v.1 d) w w' x) = (P.vert v).roll d (P.put v w x)
  op (v) : D.R → (P.vert v).Hom (P.vert v)
  sends (v) {f : D.R} (hf : f.Good D.n) : (op v f).Sends 0 0
  action (v) {f : D.R} (hf : f.Good D.n) {w w'} (hw : w + f.cost D.n ≤ w') (x) :
    P.put v w' (S.send f w w' x) = op v f (P.put v w x)

end OAI.NumberTheory.ShaFiniteness.Square.Patch
