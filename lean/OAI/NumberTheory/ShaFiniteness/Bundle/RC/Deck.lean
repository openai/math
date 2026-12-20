module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Portal
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Defs

import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Mask
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.ExistsCold
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.ExistsHeat

/-!
# Realification deck
-/

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

namespace RCPortal

variable [H.Rolls]

theorem exists_deck [StagePortalTheory] [C.FullStock] (X : C.Obj) (Y : H.Obj)
    (V : Venue K R)
    (deep : 1 ≺ t.bar) (pays : ∀ p : Nat.Primes, ★(p) ∈ t.pays) :
    ∃ (D F : Stage) (m : F.Motion),
      D.Full ∧ D.Bounded ∧ F.Full ∧ F.Bounded ∧ m.unit = 1 ∧
      Nonempty (Deck V D (fun _ => m)) := by
  have h : 1 ≺ G.res t.bar := by rtrop
  have pos : 0 < G.res t.bar := by rtrop
  obtain ⟨D,df,db,⟨c⟩⟩ := exists_cold C X
  obtain ⟨F,ff,fb,m,e,⟨q⟩⟩ := exists_heat H Y (G.res t.bar)
    (Module.finrank ℚ K) pos h
    (by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K))
    (HasSt.natCast _).bdd
  exact ⟨D,F,m,df,db,ff,fb,e, ⟨c,
    fun v => q.mask (V.panels v.1) v.2 pos, fun v => q.mask_proj (V.panels v.1) v.2 pos,
    h,pos,pays⟩⟩

end OAI.NumberTheory.ShaFiniteness.RCPortal
