module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Stationary.Watch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Guild
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Fixed

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {n : ℕ} {J : I → Type} {i : I}
variable {e : Edict M D ι}
variable {l : Launch M D}


namespace Stationary
variable [Serre.Available.{0}] (v : Stationary e o B) (r : Raisin e.st o e.head)
include v

lemma checks : o.Checks e where
  primitive X x run cube a u live k := by
    have p := (show e.loom.OK (X.obj ⊥) from run.ok ⊥).free
    obtain ⟨n0,rk⟩|⟨c,w,rfl⟩|⟨d,w,rfl⟩ := cube
    · exact null_cube v.w n0 rk p a (u _) live k
    · exact (v.convoy w).gap v.toFirm a u live
    · exact relief v.w (v.app.apart _ w) p a (u _) live k
  launch _ _ w a u live _ :=
    (v.boat w).gap v.toFirm a (afloat u) live

include r

lemma farm : Field e o B where
  firm := v.toFirm
  sky := v.clear_sky r
  shot _ _ _ p w := v.shot r p (v.app.fired _ _ _ p w)
  convoy _ w := (v.convoy w).fees v.toFirm

lemma writes : HarborWrites e o where
  laws := {
    toChecks := v.checks
    full := v.w.full
    rules := r.rules
    valid := ⟨(v.farm r).admits, fun _ _ w => v.launch (v.farm r).sky w⟩
  }
  late _ _ _ w d := v.late w d

end Stationary


theorem writeKey [Serre.Available.{0}] [RaiseKit]
    (w : Ward e.st o.duo e.head B) (b : e.Basic)
    (a : o.Approves e.st e.st.Open e.head e.toOrders) :
    HarborWrites e o :=
  Stationary.writes ⟨⟨w,b.heading⟩,a⟩ (RaiseKit.gives w b.heading)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
