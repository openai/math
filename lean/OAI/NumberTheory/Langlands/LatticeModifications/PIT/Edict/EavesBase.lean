module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

/-! # Eaves tester: retaining all the packets and arrows but with fewer relations. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Supply
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

namespace PIT
variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
variable (e : Edict M D ι) (o : Office M D)

/-- The mini tester softens all the shot declarations except `Stuck` ones. -/
@[implicit_reducible]
def Edict.mini : Edict M D ι :=
  { e with
    fired := fun b p f =>
      match b with
      | false => ∃ k, e.fired k p f
      | true => e.fired true p f ∧ Stuck e.st e.head o true p f }

namespace Edict.mini

theorem ok {p} :
    (e.mini o).program.ok p ↔ e.program.ok p :=
  ⟨fun h => ⟨h.toParcel,h.admits⟩,fun h => ⟨h.toParcel,h.admits⟩⟩

theorem candidate {n : ℕ} {c : Convoy M D n} :
    (e.mini o).loom.Candidate c ↔ e.loom.Candidate c :=
  ⟨fun h => ⟨fun s => (ok e o).mp (h.ok s),h.motion,h.sound,fun g => h.legal g⟩,
    fun h => ⟨fun s => (ok e o).mpr (h.ok s),h.motion,h.sound,fun g => h.legal g⟩⟩

variable {e}

theorem invite {k p q f} (h : e.program.inv k p q f) :
    (e.mini o).program.inv false p q f := by
  obtain ⟨h,l⟩ := h
  refine ⟨?_,l⟩
  cases h with
  | static t s => exact .static t s
  | convoy c t g => exact .convoy c ((candidate e o).mpr t) g
  | extra t =>
    cases t with
    | shot a => exact .extra (.shot ⟨_,a⟩)
    | relief a => exact .extra (.relief a)

theorem enter {k p q f} (h : e.program.Go k p q f) :
    (e.mini o).program.Go false p q f := by
  induction h with
  | invited a => exact .invited (invite o a)
  | soft _ ih => exact ih
  | id p => exact .id p
  | zero a => exact .zero a
  | add _ _ i j => exact .add i j
  | smul a _ ih => exact .smul a ih
  | seq q _ _ i j => exact .seq ((ok e o).mpr q) i j
  | wl p q r _ ih => exact .wl ((ok e o).mpr p) ((ok e o).mpr q) ((ok e o).mpr r) ih

variable {o}

private theorem offer {k p q f} (h : (e.mini o).program.inv k p q f) :
    e.program.Go k p q f := by
  obtain ⟨h,l⟩ := h
  cases h with
  | static t s => exact .invited ⟨.static t s,l⟩
  | convoy c t g => exact .invited ⟨.convoy c ((candidate e o).mp t) g,l⟩
  | extra t =>
    cases t with
    | relief a => exact .invited ⟨.extra (.relief a),l⟩
    | shot a =>
      cases k
      · obtain ⟨b,r⟩ := a
        cases b
        · exact .invited ⟨.extra (.shot r),l⟩
        · exact .soft (.invited ⟨.extra (.shot r),l⟩)
      · exact .invited ⟨.extra (.shot a.1),l⟩

theorem send {k p q f} (h : (e.mini o).program.Go k p q f) :
    e.program.Go k p q f := by
  induction h with
  | invited a => exact offer a
  | soft _ ih => exact .soft ih
  | id p => exact .id p
  | zero a => exact .zero a
  | add _ _ i j => exact .add i j
  | smul a _ ih => exact .smul a ih
  | seq q _ _ i j => exact .seq ((ok e o).mp q) i j
  | wl p q r _ ih => exact .wl ((ok e o).mp p) ((ok e o).mp q) ((ok e o).mp r) ih

variable (e o) {n : ℕ} {X : Board M D n}

theorem runs :
    (e.mini o).program.Runs X ↔ e.program.Runs X :=
  ⟨fun h => ⟨fun s => (ok e o).mp (h.ok s),fun g => send (h.go g),h.comm⟩,
    fun h => ⟨fun s => (ok e o).mpr (h.ok s),fun g => enter o (h.go g),h.comm⟩⟩

theorem cube :
    (e.mini o).program.cube X ↔ e.program.cube X :=
  or_congr .rfl (or_congr (exists_congr fun _ => and_congr (candidate e o) .rfl) .rfl)

theorem tile :
    (e.mini o).program.Tile X ↔ e.program.Tile X := by
  constructor <;> intro h
  · induction h with
    | root a b => exact .root ((runs e o).mp a) ((cube e o).mp b)
    | wl a b _ ih => exact .wl ((runs e o).mp a) ((ok e o).mp b) ih
  · induction h with
    | root a b => exact .root ((runs e o).mpr a) ((cube e o).mpr b)
    | wl a b _ ih => exact .wl ((runs e o).mpr a) ((ok e o).mpr b) ih

/-- Same underlying packets. -/
@[implicit_reducible]
def packets : (e.mini o).Packet ≃ e.Packet where
  toFun p := ⟨_,(ok e o).mp p.ok⟩
  invFun p := ⟨_,(ok e o).mpr p.ok⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Edict.mini
end PIT

end OAI.NumberTheory.Langlands.LatticeModifications
