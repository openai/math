module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Flame

/-!
# Peak Axis: Flame → Fuel
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter PIT.Forge


namespace Arena.Envelope
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

variable {d : Dawn v} {s : Stock v}

private theorem exec {u : v.Pick} {Y : Fin (n+1) → v.Years → Tokens}
    {q : Motion v.machine (n+1)} {f : ∀ j, StepOp (Y j) (ped q)}
    (h : (d.forge s n).Enables v.st q (selection u) f) :
    Executes v.st q (P.office u).toViewer (fun j => Op.ofStep (f j)) :=
  h.mono fun _ g x y e =>
    let ⟨t,h⟩ := g x y e; ⟨t, h _ rfl⟩

variable [HarborCore]

private theorem Burns.motion {W k t late} (h : P.Burns d s n W k t late)
    (veh : a.Vehicle) (q) (sl : (d.forge s n).Slice v.st W k d.rate t q) :
    P.bids.motion (d.rate t) q := by
  intro u
  obtain ⟨Y,rad,setup,sl⟩ := sl
  obtain ⟨f,en,-,rs⟩ := sl (selection u)
  have fee := (h u f setup rs).1
  obtain ⟨_,ward⟩ := veh.ward u
  have runs := (HarborCore.harbor ward veh.bond.basic.heading).runs f setup fee
  exact ⟨Y,rad,setup.usage.toAllowed,
    ⟨setup.usage.spare.roleSpare, setup.usage.regular⟩, _, exec en, runs⟩

omit [HarborCore] in
private theorem Burns.clears {W} (h : P.Burns d s n W (fun _ => 1) 1 True)
    (q) (sl : (d.forge s n).Slice v.st W (fun _ => 1) d.rate 1 q) :
    P.Clears ⟨_, d.rate 1, q⟩ := by
  rintro c _ pr u x b supp rfl cov
  obtain ⟨Y,rad,setup,sl⟩ := sl
  obtain ⟨f,en,-,rs⟩ := sl (selection u)
  exact ⟨Y,rad,_,exec en,(h u f setup rs).2 trivial c x b supp pr cov⟩

private theorem Flame.powers (h : P.Flame d s n) (veh : a.Vehicle) (g : a.Ground n) :
    P.Powers (d.forge s n) d.rate where
  axis := d.axis veh.bond.basic.heading _
  honors W hw := by
    obtain ⟨m,mg,h⟩ := (h W hw).2
    exact ⟨m,mg, fun k kg kb t p => (h k kg kb t p).motion veh⟩
  early := d.early g _
  stocks W hw := by
    obtain ⟨m,mg,-⟩ := (h W hw).2
    exact ⟨m,mg, fun _ _ _ => d.stock ..⟩
  coarse W hw := ⟨d.stock .., fun q sl =>
    ⟨(h W hw).1.motion veh q sl, (h W hw).1.clears q sl⟩⟩

end Arena.Envelope

theorem fuel [FlameLaw] [HarborCore] : FuelLaw where
  fueled g i veh z pos := by
    obtain ⟨d,eq⟩ := Arena.Dawn.exists_label veh.bond.basic.heading z pos
    obtain ⟨s,earn⟩ := i.earn
    exact ⟨_,_, (FlameLaw.flame d s g earn veh).powers veh g, le_rfl, d.lab.trans eq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
