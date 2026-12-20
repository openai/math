module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Quote

public import OAI.NumberTheory.ShaFiniteness.FS.Step
public import OAI.NumberTheory.ShaFiniteness.FS.HotSend
public import OAI.NumberTheory.ShaFiniteness.FS.Pass
public import OAI.NumberTheory.ShaFiniteness.Tape.Bridge

/-!
# Integrality of evaluation under charge

We prove local integrality (on the full reductions) of the
solution-to-slot evaluation into the charged slot. It's enough to
have a core for which move cuts are small and their views contain the
evaluations of their sections. Thus it can be used to establish the
tie axioms of the initial square.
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

structure Ready (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
    (B : S.tape.Hist) : Prop extends S.Current Good view B where
  small : B.On S.tape.Small
  cover : B.On fun X => ∀ s w, (S.ev s w).map (S.tape.sat X w) ≤ view s X

namespace Ready

variable {Good : S.tape.Cut → Prop}
variable {S view B} {m : Move D.K S.tape.Cut}

theorem tail (H : S.Ready Good view (m :: B)) : S.Ready Good view B :=
  ⟨H.toCurrent.tail,H.small.tail,H.cover.tail⟩

variable (u : FinPlace D.K)

private theorem bridge
    (H : S.Ready Good view (m :: B))
    (h : ∀ w, (S.V w).Pass u (S.hotEv s w u) (S.basesWith view B s u) (S.tape.sol B w))
    {f} (hf : D.Clears m.v m.d f) (w) :
    (S.V w).Pass u (S.hotEv s w u) (S.basesWith view (m :: B) s u)
      (S.tape.bridge B m f w) := by
  rw [Tape.bridge,sup_comm]
  have hw := S.tape.wc_bridge hf w


  refine (S.neutral _).pass_grade (S.neutral _) (S.integral_send hf.good hw)
    (S.send_spec hf.good hw u) (S.tape.neutral_sol _ _) (S.tape.neutral_sec _ _ _) ?_ ?_
  · rw [S.hotEv_send s hf.good hw]
    intro x hx hx'
    exact H.tail.sends_cons_scalar s m H.active.head hf.good hf.scalar hf.divAt u (h _ hx hx')
  · intro x hx hx'
    refine S.bases_cons_mem view B s m u
      (h _ hx ((S.V w).red_mono u (S.tape.sec_le_sol B _ w) hx')) ?_
    refine (S.ev_spec s w u).carries ?_ hx'
    exact ((S.ev s w).map_mono (S.tape.sec_le_sat B _ w)).trans
      ((H.cover.head s w).trans (S.view_le_guard ..))

variable (H : S.Ready Good view B)
include H

theorem pass_ev (w) :
    (S.V w).Pass u (S.hotEv s w u) (S.basesWith view B s u) (S.tape.sol B w) := by
  induction B generalizing w with
  | nil => exact fun _ hx _ => (S.ev_spec s w u).sends hx
  | cons m B ih =>
    obtain ⟨f,hf⟩ := D.exists_clears m.v m.nonneg
    refine ((S.V w).isClosed_pass ..).mem_of_tendsto
      ((S.tape.prefixClosed_sol _).tendsto_comap (S.tape.dist_bridge B H.small.head hf) w)
      ((eventually_ge_atTop w).mono (fun w' hw => ?_))
    have k := (H.bridge s u (ih H.tail) hf w').comp_spec
      (S.send_spec Op.good_one (D.wc_one hw) u)
      (Stage.Obj.Hom.gc _ _ _ |>.mpr le_rfl)
    rwa [S.hotEv_send_one s hw] at k


theorem integral_restrict (w) {X} (hx : (S.V w).Good X) (hle : X ≤ S.tape.sol B w) :
    ((S.V w).sub X hx).Integral (S.chargedWith view B s w) ((S.ev s w).comp X.incl) :=
  (S.integral_ev s w).pass_modify (S.basesWith view B s) (S.bases_fin view B s) hx
    (fun u _ k k' => H.pass_ev s u w k ((S.V w).red_mono u hle k'))

theorem integral_sol (w) :
    ((S.V w).sub _ (S.tape.neutral_sol B w).good).Integral (S.chargedWith view B s w)
      ((S.ev s w).comp (S.tape.sol B w).incl) :=
  H.integral_restrict s w _ le_rfl

theorem integral_sec (X w) :
    ((S.V w).sub _ (S.tape.neutral_sec B X w).good).Integral (S.chargedWith view B s w)
      ((S.ev s w).comp (S.tape.sec B X w).incl) :=
  H.integral_restrict s w _ (S.tape.sec_le_sol B X w)


theorem quote_restrict (w) {X} (hx : (S.V w).Neutral X) (hle : X ≤ S.tape.sol B w) :
    (S.chargedWith view B s w).Quote ((S.ev s w).map X) 0 := by
  have k := (S.neutral w).sub hx
  have q := (k.quote k.top).map (H.integral_restrict s w hx.good hle)
  rw [Stage.Obj.Hom.comp_map] at q
  simpa using q

theorem quote_sol (w) :
    (S.chargedWith view B s w).Quote ((S.ev s w).map (S.tape.sol B w)) 0 :=
  H.quote_restrict s w (S.tape.neutral_sol B w) le_rfl

theorem quote_sec (X w) :
    (S.chargedWith view B s w).Quote ((S.ev s w).map (S.tape.sec B X w)) 0 :=
  H.quote_restrict s w (S.tape.neutral_sec B X w) (S.tape.sec_le_sol B X w)

end Ready
end Square
end OAI.NumberTheory.ShaFiniteness
