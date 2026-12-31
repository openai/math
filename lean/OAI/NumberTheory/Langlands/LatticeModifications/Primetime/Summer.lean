module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slot.Weight
import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Peeling

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Zoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Screenplay
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.RelayRace

/-!
# Season of previews
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open PIT Supply Keel Filter Cuisine Cube Sleeve
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I} {v : Viewer M}
variable {t : Stereo.Twin} {Z : Type}


abbrev Summer (C : Calendar) := ∀ e, Booth (C.v e)

variable {C : Calendar}

abbrev Summer.booth (k : Summer C) : Booth C.viewer :=
  fun a b c => C.torch (fun e => k e a b c)

structure OnSite (u : Promoter v) : Prop where
  adjusted : u.s.Adjusted
  bare :
    (bareOffice u.s.F v).duo.Rates u.s (bareHead u.s.F) ∧
    (bareOffice u.s.F v).duo.Peer u.s (bareHead u.s.F)
  lit :
    (along u.s.F u.aperture u.torches).Rates u.s u.head ∧
    (along u.s.F u.aperture u.torches).Peer u.s u.head

abbrev InTown (u : Promoter v) (J : UFrame ℕ) :=
  u.narrow.Peer (Course.station J u.s) u.head

namespace Zoom

variable {T : C.Track} {k : Summer C} {z : Zoom t Z}

theorem signal {b : Bool}
    (on : OnSite (z.promoter T.era k.booth b))
    (coarse : ∀ᶠ e in C.V.f, InTown (z.promoter (T.row e) (k e) b) (C.J e))
    {w : Qty} {r : ℚ} (turn : XP.Live (subface t b) (z.aperture b) w r) :
    Signal (z.promoter T.era k.booth b) (fun e => z.promoter (T.row e) (k e) b) w r where
  nonneg := turn.white.nonneg
  same := rfl
  station := .of_forall (fun _ => rfl)
  promo := .of_forall (fun _ => ⟨le_rfl, turn⟩)
  adjusted := on.adjusted
  bare _ := on.bare
  lit _ := on.lit
  towers _ := coarse.mono (fun _ g => ⟨trivial, g, rfl, rfl, rfl⟩)

variable [Serre.Available.{0}] [GeneralizedBooleanAlgebra Z]

abbrev series (z : Zoom t Z) (T : C.Track) (k : Summer C)
    (r : Recipe C.U C.viewer.lamp Z) : Program T.era C.viewer Z :=
  z.program T.era k.booth r

abbrev rerun (z : Zoom t Z) (T : C.Track) (k : Summer C)
    (r : ∀ e, ℕ → Recipe (C.W e) (C.v e).lamp Z)
    (e : C.E) : Sleeve.Plan (T.row e) (C.v e) Z :=
  z.plan (T.row e) (k e) (r e)

end Zoom

variable [Serre.Available.{0}] [GeneralizedBooleanAlgebra Z]

abbrev Reruns (C : Calendar) (Z : Type) :=
  ∀ e, ℕ → Recipe (C.W e) (C.v e).lamp Z

abbrev Reruns.atRow (r : Reruns C Z) (j : C.Row) :=
  r j.1 j.2

/-- Joint kernel agreement. This has nothing to do with XP. -/
structure Shared (T : C.Track) (wide : Qty → Prop)
    (r : Recipe C.U C.viewer.lamp Z) (v : Reruns C Z) : Prop where
  caption {A m x E c} : wide x → Slot (M := C.machine) T.era A m x E c →
    Caption C.replay r v.atRow x (.word A E)
  forward {A m x E c B n y D d} :
    wide x → Slot (M := C.machine) T.era A m x E c →
    wide y → Slot (M := C.machine) T.era B n y D d → x ≤ y →
    ∀ f : Tape C.machine (.word A E) (.word B D), ∀ᶠ j in C.frame.f, ∀ z,
      (mealMap (C.W j.1) (C.v j.1).lamp (snipTape C.replay f j)).push
          ((v.atRow j).k x (snippet C.replay (.word A E) j) z) ≤
        (v.atRow j).k y (snippet C.replay (.word B D) j) z

structure Zoom.Set (z : Zoom t Z) (s : Station I) : Prop where
  sound : z.σ.Sound
  pos (a : Bool) : 0 < z.aperture a
  face : s.F = t.face

structure Filmed (u : Promoter v) : Prop extends OnSite u where
  salad : ∃ vol, Calories u.s v.lamp vol ∧ Salad u.s v.lamp vol
  tight {x b} : XP.Live u.s.F u.aperture x b →
    Tight u.s x x (u.torches b false) (u.torches b false)

structure Facilities (s : Station I) (v : Viewer M) : Prop where
  wealth : Wealth M
  solo : M.SoloSlot s.U
  calories : ∃ vol, Calories s v.lamp vol

structure Season (T : C.Track) (z : Zoom t Z) (k : Summer C)
    (r : Recipe C.U C.viewer.lamp Z) (v : Reruns C Z) :
    Prop extends z.Set T.era where
  facilities : Facilities T.era C.viewer
  filmed (a) : Filmed (z.promoter T.era k.booth a)
  coarse (a) : ∀ᶠ e in C.V.f, InTown (z.promoter (T.row e) (k e) a) (C.J e)
  shared : Shared T z.σ.Wide r v
  preview : ∀ᶠ e in C.V.f, Preview (z.rerun T k v e) (C.J e)

omit [Serre.Available] in
theorem tandem_start {x a} {S T : Finset ℕ} (h : Tandem s v.lamp S T x a)
    (f : I → Tokens → Prop) :
    Tandem { s with starts := f } v.lamp S T x a where
  white := h.white
  width := by
    obtain ⟨y, ⟨a,b,c,d⟩, w⟩ := h.width
    exact ⟨y, ⟨a,b,c,d⟩, w⟩
  allowed := h.allowed
  spare := h.spare
  left := h.left
  right := h.right
  holds := h.holds

namespace Season
variable {T : C.Track} {z : Zoom t Z} {k : Summer C}
    {r : Recipe C.U C.viewer.lamp Z} {v' : Reruns C Z}
    (h : Season T z k r v')

include h

theorem screenplay :
    Screenplay (z.series T k r) (z.rerun T k v') where
  pad := by
    obtain ⟨_, cal⟩ := h.facilities.calories
    exact le_of_eq cal.pad.symm
  preview := h.preview
  signal := Zoom.signal (h.filmed _).toOnSite (h.coarse _)
  lease g := .of_forall (fun _ => g)
  invoice _ _ := tendsto_const_nhds
  cross _ _ g := .of_forall (fun _ => g)
  allow _ _ g := .of_forall (fun _ => g)
  caption := by
    rintro _ _ _ _ ⟨aim, _, _, _, _, slot, rfl⟩
    exact h.shared.caption aim.wide slot
  edges := by
    rintro _ _ _ _ _ _ _ ⟨ax, _, _, _, _, sx, rfl⟩ ⟨ay, _, _, _, _, sy, rfl⟩
    exact h.shared.forward ax.wide sx ay.wide sy
  ep := by
    rintro a x b _ ⟨aim, A, m, E, c, slot, rfl⟩
    obtain ⟨_, cal⟩ := h.facilities.calories
    obtain ⟨vol, unary, salad⟩ := (h.filmed a).salad
    let u := z.promoter T.era k.booth a
    let s := { T.era with starts := u.s.starts }
    have av := bay_avenue h.sound a
    have f : s.F = t.face := h.face
    have eq : s.onSlots (z.lane a) = u.s := by
      have proj : s.F.onSlots (z.lane a) = u.s.F := f.symm ▸ av.fx
      exact congrArg (fun g => { s with F := g }) proj
    have peel : Peeler s C.viewer.lamp (z.lane a) (z.lane (!a)) :=
      ⟨h.facilities.solo, av.apart, f.symm ▸ le_of_eq av.lanes, eq.symm ▸ ⟨_, unary⟩⟩
    have live := (Aim.project aim av).live av.run (h.pos a)
    have tg := (h.filmed a).tight live
    exact settles_peel C.frame (fun j => C.W j.1) s rfl
      (vol := vol) (eq.symm ▸ salad) h.facilities.wealth peel
      (tandem_start (cal.tandem slot.swarm _ _) u.s.starts)
      (P := u.torches b false) (eq.symm ▸ tg)

theorem air [AirAPI] [C.U.CI] :
    (z.series T k r).OnAir :=
  onAir h.screenplay

end Season

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
