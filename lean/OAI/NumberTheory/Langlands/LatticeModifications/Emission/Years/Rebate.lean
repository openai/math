module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.VigilAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Reap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.CarryBack
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Theorem
import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Collect
import OAI.NumberTheory.Langlands.LatticeModifications.Till.LeagueWard

/-!
# Rebates over reaped choirs

Calculates the wage of the sampled bare small placement by collecting
the family's wage; proves calmness when each active rig has a flock.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open Supply _root_.Filter Lab Wall Ordnance.ChartBook

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
    {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {x : Years K S} {π : (W.bind Z).Reindex U}
    {F : Face} {m : S.Records} {R : Roster} {S' : Wall.Shape R}
    {Q : Counter S' F} {c : Seal.Mode} {p : x.Buttons} {s : ℕ → ℕ}

variable [VigilAPI]

theorem Backlit.flush {n δ P} (h : x.Backlit U m Q n δ P) : P.Flush c n := by
  obtain ⟨_,_,h,rfl⟩ := h
  obtain ⟨_,_,f,rfl⟩ := h.fits
  exact VigilAPI.flush f c

variable [BareLaw] [DayLaw] [BookLaw] [Price.InitialAPI] [SealLaw]
variable {A : Ordnance S'} {b : A.ChartBook F}

theorem Choir.scan_calm (h : x.Choir π p s F m) (r : x.Reaped c π F m)
    (e : ∀ i, b.Stand (x.scenes π F m i))
    (lit : ∀ ⦃z⦄, b.shelf.Active z →
      x.Flock π F m (b.q z) (fun i => (e i).book z)) :
    ((Bounty.group W (fun i => (e i).bounty c)).back
      ((bareDepot K c).scan x π F m) 1).Calm := by
  have f := bareLaw K c
  have a := f.base.bench h.full
  have d : Venue.Crew W (fun i => (x.scenes π F m i).sec c) :=
    ⟨h.ci, inferInstanceAs (Finite ↥F), _, h.rows.mono fun _ u => f.base.bench u⟩
  have k := f.scanRules.passport h
  intro X
  constructor
  intro z hz u v hu hv w
  -- Apply recovery at this rig: sampling into the paid merger.
  let r₀ : Recovery.Bundle W (b.q z) :=
    ⟨x.scenes π F m,c,fun i => (e i).book z⟩
  have bright := h.full.choose_spec.bright
  have ready : (x.scene U F m).Ready := (h.full.choose_spec.lights c).ready
  have rebate := VigilAPI.rebate h.ci bright ready r (lit hz)
  obtain ⟨n,_,_,flight⟩ := lit hz
  let g := (bareDepot K c).scan x π F m
  have elig : r₀.Eligible g n :=
    ⟨⟨hz.healthy,d,h.rows.mono (fun _ u => (u.choose_spec.lights c).ready),
      flight.mono (fun _ u => u.flush),
      fun _ hy => (k.open_quotes hy).shows a d.mix.bench hy hy⟩,ready,rebate⟩
  obtain ⟨_,rev⟩ := Recovery.revivalLaw.revive elig
  -- The wage payment on this same lift has no discrepancy there.
  let pay s := Venue.pool W r₀.flat (fun i => (r₀.P i).issue c s)
  change g.collect 1 (pay u) X = g.collect 1 (pay v) X
  rw [DG.DMap.collect_one, DG.DMap.collect_one,
    ← rev.payroll elig.toIntact hu, ← rev.payroll elig.toIntact hv]
  have l := elig.toIntact.league
  exact l.ward_eq (l.lift _) hu hv w (rev.ward X)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
