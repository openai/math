module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Vital
public import OAI.NumberTheory.Langlands.LatticeModifications.Matched
public import OAI.NumberTheory.Langlands.LatticeModifications.Standing
public import OAI.NumberTheory.Langlands.LatticeModifications.Lateral

/-!
# Heat: tail activation power of a station

For surface currency on a viewport. Generic commitment to activate
any aligned lens in a static limiting scene. Includes generalized
landings (e.g. ticketed ports). Separately for deep widths, with a unary
hypothesis there.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Wall AG Sampling Campaign Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*} {A : Type*} [Lattice A]

namespace Campaign

variable {U : UFrame I} {B : Type} [Fintype B] [DecidableEq B]
  {Q : Shape (l.roster B)} {C : Scene Q l.field}
  {D J : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D] [SMul J C.Strings]

structure Fluent (r : Station I l y) (a : Badges) (v : Viewport U)
    (E : Surface (U.Sky (r.poses a)) A)
    (w : Watcher r.v Q) (hv : w.view.Views a.slots) (f : Lens C)
    (L : Landing l B D) (G : Plaques J D) : Prop where
  tuned (h g : Sticker G C.Strings) (T : Booth G C.Strings) (t c : ℝ) (ht : 0 < t)
      (M : Layout l y a.slots) (act : M.Active r.v0.tariff U r.v) :
    f.Steady c → h.Regular C.ball c → g.Regular C.ball c →
    f.Trap h → T.ball = C.ball →
    ∀ {ε μ}, 0 < ε → 0 < μ → c ≤ μ⁻¹ → M.gap ≤ μ⁻¹ → f.Shot T h g t ε μ μ →
      (w.wharf r a hv rfl C L .ord M v E).Tuned
        (L.port T (VG l.field.K)) h.atD g.atD t ε μ
  fill (h : Sticker G C.Strings) (c d : ℝ) (dp : 0 < d) :
    f.Steady c → h.Regular C.ball c → f.Trap h →
    ∀ x, (w.roll r a hv C L (.depth d)).Strikes E x h.atD →
      (w.roll r a hv C L .ord).Strikes E x h.atD

variable {L : Lens C} {G : Plaques J D} {h g : Sticker G C.Strings}

omit [SMul J C.Strings] in
lemma Lens.Shot.reduce {T : Booth G C.Strings} {t δ ξ ξ' ν ν' : ℝ}
    (shot : L.Shot T h g t δ ξ ν)
    (ht : 0 ≤ t) (hx : ξ' ≤ ξ) (hv : ν' ≤ ν) :
    L.Shot T h g t δ ξ' ν' := by
  intro α W M wavy bound challenge
  obtain ⟨b,low,tape,z,hz⟩ := shot _ _ _ wavy bound challenge
  exact ⟨b,low.trans (neg_le_neg hv),tape,z,
    hz.trans_le (mul_le_mul_of_nonneg_left (by gcongr) ht)⟩

lemma dial_margin {x : ℝ} (xp : 0 < x) (c g : ℝ) :
    ∃ μ > 0, μ ≤ x ∧ c ≤ μ⁻¹ ∧ g ≤ μ⁻¹ := by
  let b := max c (max g x⁻¹)
  have xb : x⁻¹ ≤ b := le_trans (le_max_right ..) (le_max_right ..)
  have bp := (inv_pos.mpr xp).trans_le xb
  refine ⟨_,inv_pos.mpr bp,(inv_le_comm₀ bp xp).mpr xb,?_⟩
  rw [inv_inv]
  exact ⟨le_max_left .., le_trans (le_max_left ..) (le_max_right ..)⟩


theorem Fluent.toll {r : Station I l y} {a : Badges} {v : Viewport U}
    {E : Surface (U.Sky (r.poses a)) A}
    {w : Watcher r.v Q} {hv : w.view.Views a.slots} {f : Lens C}
    {L : Landing l B D}
    (law : Fluent r a v E w hv f L G)
    (h g : Sticker G C.Strings) (T : Booth G C.Strings) (t c : ℝ) (ht : 0 < t)
      (M : Layout l y a.slots) (act : M.Active r.v0.tariff U r.v) :
    f.Steady c → h.Regular C.ball c → g.Regular C.ball c →
    f.Trap h → T.ball = C.ball → f.Flashes T h g t →
      (w.wharf r a hv rfl C L .ord M v E).TollLaw
        (L.port T (VG l.field.K)) h.atD g.atD t := by
  intro steady hh gg trap ball flashes ε ep
  obtain ⟨ξ',xp,ν,np,shot⟩ := flashes ε ep
  obtain ⟨μ,mp,size,cmin,gap⟩ := dial_margin (lt_min xp np) c M.gap
  exact ⟨μ,mp,law.tuned h g T t c ht M act steady hh gg trap ball ep mp cmin gap
    (shot.reduce ht.le (le_min_iff.mp size).1 (le_min_iff.mp size).2)⟩

end Campaign

namespace Station

variable [Ranked A] [Lowers A] [OrderBot A]
  (U : UFrame I) (r : Station I l y) (a : Badges) (P : Reserve)
  (v : Viewport U) (E : Surface (U.Sky (r.poses a)) A)

structure Hot : Prop extends Treasurer r a v E where
  width : Tendsto v.width U.f (𝓝 1)
  vital {B : Type} [Fintype B] [DecidableEq B] {Q : Shape (l.roster B)}
      {C : Scene Q l.field} {w : Watcher r.v Q} {hv : w.view.Views a.slots} {f : Lens C}
      (sees : w.view.Sees r.v0 C)
      (matched : w.view.Matched r.v0 r.s0 r.x P a C f.w f.V) :
    VitalAt r a v E w hv f
  lateral {B : Type} [Fintype B] [DecidableEq B] {Q : Shape (l.roster B)}
      {C : Scene Q l.field} {w : Watcher r.v Q} {hv : w.view.Views a.slots} {f : Lens C}
      (sees : w.view.Sees r.v0 C)
      (matched : w.view.Matched r.v0 r.s0 r.x P a C f.w f.V)
      {D J : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
      [MulAction Jᵐᵒᵖ D] [SMul J C.Strings] {L : Landing l B D} {G : Plaques J D}
      (t : Lateral L J C) :
    Fluent r a v E w hv f L G

structure Uncapped : Prop extends Treasurer r a v E where
  width : Tendsto v.width U.f atTop
  vital {B : Type} [Fintype B] [DecidableEq B] {Q : Shape (l.roster B)}
      {C : Scene Q l.field} {w : Watcher r.v Q} {hv : w.view.Views a.slots} {f : Lens C}
      (sees : w.view.Sees r.v0 C)
      (matched : w.view.Matched r.v0 r.s0 r.x P a C f.w f.V)
      (unary : a.slots.card = 1) :
    UnboundedAt r a v E w hv f

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
