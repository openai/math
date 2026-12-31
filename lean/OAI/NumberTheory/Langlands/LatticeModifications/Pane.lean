module
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

public import OAI.NumberTheory.Langlands.LatticeModifications.SunDial
public import OAI.NumberTheory.Langlands.LatticeModifications.TillLink

/-!
# Sale link along a white window
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open _root_.CategoryTheory DG Supply Lab Probe

namespace Supply.Face

variable (F G : Face)

theorem window_enters : (F.window F).route.Enters F.cone F.cone := by
  rw [window_route,route_self]
  exact Route.enters_id _

theorem window_face (z) :
    (F.window G).route z = F.route G ((F.window F).route z) := by
  rw [window_route,window_route,route_self]
  rfl

theorem plain_live (sub : F ⊆ G) (slots : F.slots = G.slots) (w d) :
    F.plainHead.live w d → G.plainHead.live w d := by
  rintro ⟨supp,pos,slots'⟩
  exact ⟨fun c j => supp c fun h => j (sub h),pos, slots ▸ slots'⟩

end Supply.Face

namespace PIT.TillLink
variable {I I' D E : Type} [AddCommGroup D] [AddCommGroup E]
variable {M : Machine I} {N : Machine I'} {F G : Face}
variable {B : Playbill M D F} {C : Playbill N E G}
variable {d : F → ℕ} {a : Abacus M D (Line ℚ d)} {b : Abacus N E (Line ℚ d)}

/-- A sale link on the standard width window of a face. -/
def pane {f : B.seeds.Map C.seeds} {n} {x y r : ℝ}
    (src : a.Valid B (F.window F) x (.id _))
    (tgt : b.Valid C (F.window G) y f)
    (k : B.Stocked n) (orth : B.test.cone = F.cone)
    (h : Roll.Faired B.reader.heart C.reader.heart (a.roll B) ((b.roll C).pre f) x y r) :
    TillLink B C f F.cone (F.route G) r where
  σ := F
  d := d
  s := F.window F
  t := F.window G
  route := F.window_face G
  covers := F.window_covers
  a := a
  b := b
  x := x
  y := y
  src := src
  tgt := tgt
  high := src.high k (by rw [orth]; exact F.window_enters)
  faired := h

end PIT.TillLink

end OAI.NumberTheory.Langlands.LatticeModifications
