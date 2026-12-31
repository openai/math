module

public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootRecord
public import OAI.NumberTheory.Langlands.LatticeModifications.Smooth

/-!
# Canonical year record on any inventory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped Topology

open Supply

def autofill {s : Script} (q : s.Request) (t : Tray) : s.Record where
  tray := t
  plan := (Agenda.autoPlan q.agenda).repair
  scale := q.scale t

lemma autofill_sound {s : Script} (q : s.Request) {t : Tray} (h : t.Names) :
    (autofill q t).Sound where
  names := h
  on_tray := Script.Plan.on_repair _ _

variable {I : Type} {s : Theme I} {U : UFrame I} {f : Face}
  {x : s.Patch} {A : Badges} {z : I → Badge → ℕ}

lemma zoom_big (h : Terrain.On U f A z) {b} (hb : b ∈ A) :
    Tendsto (fun i => z i b) U.f atTop := by
  have h' : Tendsto (fun i => Real.exp 1 + ((z i b : ℝ) + 1)) U.f atTop := h.flight.big b hb
  apply tendsto_atTop.2
  intro n
  filter_upwards [h'.eventually (eventually_ge_atTop (Real.exp 1 + ((n:ℝ) + 1)))]
    with i hi
  exact_mod_cast (le_of_add_le_add_right (le_of_add_le_add_left hi))

lemma autofill_checks
    (h : Terrain.On U f A z)
    (ok : Agenda.Works x.agenda U A z) (t : I → Tray) :
    Agenda.Checks x.agenda U (fun i => A.withZoom (z i))
      (fun i => (autofill (x i) (t i)).plan) :=
  ok.repair (.of_forall fun _ => rfl)
    (ok.auto (.of_forall fun _ => rfl) (fun _ hb => zoom_big h hb))

end OAI.NumberTheory.Langlands.LatticeModifications.Place
