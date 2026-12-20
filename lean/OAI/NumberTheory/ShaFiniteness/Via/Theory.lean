module

public import OAI.NumberTheory.ShaFiniteness.Fee.Value
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Defs

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits Stage StagePortal WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {I : Type} {D : Script}

abbrev requestAt {A : I → Cabinet D} {M : Menu}
    (h : ∀ i, M ≤ (A i).menu) (t : M) (i : I) : (A i).menu :=
  ⟨_, h i t.prop⟩

structure ScoreScale.FitsCabinet (s : ScoreScale I) (A : I → Cabinet D) (M : Menu) : Prop where
  sub : ∀ i, M ≤ (A i).menu
  reads_V (w) : s.Reads (fun i => ((A i).V w).obj.vol) (max w 0)
  reads_slot (t : M) :
    s.Reads (fun i => ((A i).slot (requestAt sub t i)).obj.vol) t.val.width
  fee_bound (t : M) : s.Bound (fun i => (A i).ordinary (requestAt sub t i))
  surj (t : M) : ∃ w, ∀ᶠ i in s.filter, Function.Surjective ((A i).ev (requestAt sub t i) w)

structure CabinetPortal (s : ScoreScale I) (A : I → Cabinet D) (S : Square D) where
  sub : ∀ i, S.menu ≤ (A i).menu
  cold : StagePortal s (fun i => (A i).W.C) S.W.C
  vLink (w) : cold.Link (fun i => ((A i).V w).obj) (S.V w).obj
  sLink (t) : cold.Link (fun i => ((A i).slot (requestAt sub t i)).obj) (S.slot t).obj
  map_ev (t w) : (vLink w).map (sLink t) (fun i => (A i).ev (requestAt sub t i) w) = S.ev t w
  map_send (T w w') :
    (vLink w).map (vLink w') (fun i => (A i).send T w w') = S.send T w w'
  map_act (t T) :
    (sLink t).map (sLink t) (fun i => ((A i).slot (requestAt sub t i)).act T) =
      (S.slot t).act T
  map_res (t r) :
    (sLink t).map (sLink r) (fun i => (A i).res (requestAt sub t i) (requestAt sub r i)) =
      S.res t r
  neutral (w X) :
    (∀ᶠ i in s.filter, ((A i).V w).Neutral (X i)) → (S.V w).Neutral ((vLink w).cut X)
  cal (t X) :
    (∀ᶠ i in s.filter, ((A i).slot (requestAt sub t i)).Cal (X i)) →
      (S.slot t).Cal ((sLink t).cut X)
  fee_le {f : Fee D} {b} : f.Valid S.menu → s.Reads (fun i => (A i).fee f) b → S.fee f ≤ b

class CabinetPortalTheory : Prop where
  create {I : Type} {D : Script} {s : ScoreScale I} {A : I → Cabinet D} {M : Menu} :
    s.Free → s.FitsCabinet A M →
    ∃ S : Square D, S.menu = M ∧ Nonempty (CabinetPortal s A S)

end OAI.NumberTheory.ShaFiniteness
