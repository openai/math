module

import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slot.Weight
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Bolster
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Duet
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.NormNum
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Depot
import OAI.NumberTheory.Langlands.ULPlan.Complete
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Boost.Run.PressPay
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Boost.Run.PressYarn

/-!
# Preview issuance at a printshop
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Mandate
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}

open Cuisine
variable {r : Cab M P}

open Peak Rees LongBridge
variable [Serre.Available.{0}]

namespace Boost

variable {e : Staff M} {m : Boost P} {J : UFrame ℕ} {b : Slate r}
    {c : Census} {g : Sovereign} {h : ℚ} {wash : Wash r.U r.lamp r.bare.lamp}
    {recipe : Recipe r.U r.bare.lamp (Worth.Mask S)} {w : Printshop r e}

namespace Run

variable [ShadeTools]
    [LengthComplete (bowl (r.station P.F).U r.bare.lamp).C]

private lemma live_cap (k : Run r) {z a x u u' δ ε} (t : Thick z)
    (l : k.b.lease a x u) (l' : k.b.lease (!a) x u')
    (cap : k.m.Capped k.J k.c k.g k.h k.w z a x u u' δ) (pos : 0 < ε) :
    ∀ᶠ i in k.J.f, ∀ {A m E c}, Slot (M := M) (r.station P.F) A m x E c →
      (len _).sb (k.plan.spot i z a x u (.word A E) ⊔
        k.plan.spot i z (!a) x u' (.word A E)) ≤ c * δ + ε*c := by
  have bit : 0 < ε/5 := div_pos pos (by norm_num)
  filter_upwards [k.staged _ t, k.stops t l, k.stops t l', k.admits t l bit,
    k.admits t l' bit, cap _ bit] with i st s s' adm adm' bound
  obtain ⟨o,g⟩ := st
  have cast : k.choir.casts (k.pitch o) (k.stamp o) := ⟨o,g,rfl⟩
  intro A m E c slot
  exact Pitch.duet (k.solo _ _ cast).toWorks (adm _ _ cast) (adm' _ _ cast) slot
    (bound _ g.1 g.2 (s o g) (s' o g) slot)

private lemma capacity (k : Run r) (caps : Caps k.J k.b k.wash.S k.c k.g k.h k.w) :
    k.plan.Capacity k.J := by
  intro a x u u' l l' z δ al ε pos
  obtain ⟨thin,thick⟩ := caps l l' al
  by_cases t : Thick z
  · obtain ⟨m,w,s,p,c⟩ := thick t
    let k' := { k with m := m, warm := w, staged := s, poised := p }
    exact live_cap k' t l l' c pos
  · filter_upwards [k.dead t l] with i d
    intro A m E c slot
    refine ((len _).sb_le _).trans ((d.empty slot).le.trans ?_)
    exact add_nonneg (mul_nonneg slot.nonneg (thin t)) (mul_nonneg pos.le slot.nonneg)

private theorem bolster (k : Run r) [Keel.PivotLaw] (caps : Caps k.J k.b k.wash.S k.c k.g k.h k.w) :
    k.m.Bolster k.J k.b k.recipe := by
  have chorus : k.choir.Chorus k.J := {
    exists_live := k.live
    casting := k.casting
    solo := fun _ => .of_forall fun _ => k.solo
    admits := fun t l _ => k.admits t l
    dead := fun t l => k.dead t l
    crosses := fun t l => k.crosses t l
    tickets := fun turn => (k.offers turn).imp fun _ ⟨o,q⟩ => ⟨o,fun z _ => k.tickets turn q z⟩
  }
  exact ⟨chorus.preview (capacity k caps), fun turn => k.offers turn,
    fun turn _ q => chorus.courts (fun z _ => k.tickets turn q z)⟩

end Run

variable [r.U.CI] [Keel.PivotLaw] [ShadeTools]

theorem bolster
    (depot : Depot c g h wash recipe w)
    (warm : m.Warm J b wash.S)
    (staged : m.Staged J c g)
    (poised : m.Poised J b c g h w)
    (caps : Caps J b wash.S c g h w) :
    m.Bolster J b recipe := by
  let : LengthComplete (bowl (r.station P.F).U r.bare.lamp).C :=
    inferInstanceAs (LengthComplete (plank r.U r.bare.lamp).cat)
  exact Run.bolster ⟨c,g,h,wash,recipe,e,w,m,J,b,depot,warm,staged,poised⟩ caps
