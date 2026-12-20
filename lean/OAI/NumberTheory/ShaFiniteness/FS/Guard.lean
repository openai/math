module

public import OAI.NumberTheory.ShaFiniteness.FS.Charge
public import OAI.NumberTheory.ShaFiniteness.FS.Fine
public import OAI.NumberTheory.ShaFiniteness.FS.RedSplit

/-!
# Protected cuts in a history

For local action, only the branches over a protected place need
to preserve the corresponding cut of the register.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]
namespace Square

variable (S : Square D)
  (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
  (B : S.tape.Hist) (s : S.menu)

structure Current (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
    (B : S.tape.Hist) : Prop where
  core : S.Core Good view
  active : B.Active
  good : B.On Good

/-- Local compatibility with the history. -/
def Honors (u : FinPlace D.K) (T : D.Bop) : Prop :=
  ∀ m ∈ B, ∀ σ, D.here u σ = m.v → S.tape.Stable (T σ) m.X

theorem view_le_guard (m u) : view s m.X ≤ S.guard view s m u := le_sup_left

open Classical in
theorem branch_guard (m u σ) :
    (S.slot s).branch σ (S.guard view s m u) =
      if D.here u σ = m.v then (S.slot s).branch σ (view s m.X)
      else (S.slot s).branch σ ⊤ := by
  rw [guard, BAction.branch_sup, Stage.Obj.Hom.range,
    (S.slot s).branch_pr]
  by_cases h : D.here u σ = m.v
  · simp [h]
  · simpa [h] using (S.slot s).branch_mono σ (le_top (a := view s m.X))

variable {Good : S.tape.Cut → Prop}
variable {S view B}

namespace Core

variable (H : S.Core Good view)
include H


theorem cal_view {X} (hx : Good X) : (S.slot s).Cal (view s X) :=
  (S.full s).cal_split (H.split s hx) fun σ => H.cal_branch s σ hx

variable {m : Move D.K S.tape.Cut}

theorem split_guard (hm : Good m.X) (u) : (S.slot s).Split (S.guard view s m u) :=
  (H.split s hm).sup ((S.slot s).split_top.map (D.rat_proj _))

theorem cal_guard (hm : Good m.X) (u) : (S.slot s).Cal (S.guard view s m u) := by
  apply (S.full s).cal_split (H.split_guard s hm u)
  intro σ
  rw [S.branch_guard]
  split
  · exact H.cal_branch s σ hm
  · simpa only [H.view_top] using H.cal_branch s σ H.top

theorem stable_guard (hm : Good m.X) {u} {T : D.Bop} (ht : T.Rat)
    (h : ∀ σ, D.here u σ = m.v → S.tape.Stable (T σ) m.X) :
    ((S.slot s).act T).Stable (S.guard view s m u) := by
  refine (H.split_guard s hm u).le_iff.mpr ?_
  intro σ
  rw [(S.slot s).branch_act σ ht,S.branch_guard]
  split <;> rw [← (S.slot s).branch_vert σ (ht σ)] <;> apply (S.slot s).branch_mono
  · exact (H.stable_view_iff s hm (ht σ)).mpr (h σ ‹_›)
  · exact le_top

end Core

theorem honors_lift {T : D.R} (h : B.On (S.tape.Stable T)) (u) :
    S.Honors B u (D.lift T) :=
  fun m hm _ _ => h m hm

namespace Current
variable (H : S.Current Good view B)
include H


theorem adm : B.On S.tape.Adm := H.good.imp fun _ => H.core.adm

theorem honors_scalar {T : D.Bop} (ht : T.Rat) (hs : T.Scalar) (u) : S.Honors B u T :=
  fun m hm σ _ => S.tape.stable_scalar (ht σ) (hs σ) (H.adm m hm)

theorem honors_pow (q d u) : S.Honors B u (D.lift (D.pow q d)) :=
  H.honors_scalar (D.rat_lift (D.rat_pow ..)) (D.scalar_lift (D.scalar_pow ..)) u

theorem honors_proj (A u) : S.Honors B u (D.proj A) := by
  refine H.honors_scalar (D.rat_proj A) (fun σ => ?_) u
  rw [D.proj_apply]
  split
  · exact Op.scalar_one'
  · exact Op.scalar_zero'

omit H in
theorem tail {m} (h : S.Current Good view (m :: B)) : S.Current Good view B :=
  ⟨h.core,h.active.tail,h.good.tail⟩

end Current
end Square

theorem FS.Valid.current {S : FS D} {B} (H : S.Valid B) : S.Current S.Good S.view B :=
  ⟨S.tie.toCore,H.active,H.good⟩

end OAI.NumberTheory.ShaFiniteness
