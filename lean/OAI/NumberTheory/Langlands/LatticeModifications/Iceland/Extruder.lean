module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iceland.Blizzard
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryPoints
import OAI.NumberTheory.Langlands.BUP.Matches.UltraPhase
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Wind
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Spark

/-! # Fuel extrusion -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iceland
open Emission Supply Pair Illum DG Cryos Lab

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] [Db.Law] [BUP.Law]
variable [PowerAPI]

open _root_.Filter Topology

section

variable {I : Type} {U : UFrame I} [U.CI]
    {f : Starlight} {F : Face} {m : f.records I}
    {O : Objective (f.years I) U F m} {g : Focus O} {e : Spool f U} {a : O.Scope}
    (d : O.Acc) (k : Mount e g) (r : Illum.Lens g) (u : a.Open)

omit [Db.Law] [PowerAPI] in
private lemma limit_iff (Q : I → Price O.C) (m : O.future.MatchesNow Q) (χ) :
    Beckons d (fun i X ↦ ((Q i).Z X).re) χ ↔
    ∀ X, χ X = ((O.future.nowPrice Q m.priced).Z (d.obj X)).re := by
  have b : Beckons d (fun i X ↦ ((Q i).Z X).re) (fun X ↦ ((O.future.nowPrice Q m.priced).Z (d.obj X)).re) := by
    intro X Y iso
    dsimp only
    erw [(O.future.nowPrice Q m.priced).Z_iso iso.some]
    exact (Complex.continuous_re.tendsto _).comp (m.tendsto_Z Y)
  refine ⟨fun beck X ↦ ?_, fun h ↦ (funext h).symm ▸ b⟩
  obtain ⟨Y, i⟩ := m.valid.exists_rep (d.obj X)
  exact tendsto_nhds_unique (beck X Y ⟨i.some.symm⟩) (b X Y ⟨i.some.symm⟩)

omit [Db.Law] [BUP.Law] [PowerAPI] [U.CI] in
private theorem moves (P : Price O.C) (m : O.future.MatchesNow (fun _ ↦ P))
    (Q : I → Price O.C) (disp : ∀ i, P.Disp (Q i) (1 / 100))
    (mass : ∀ i X, (Q i).mass X ≤ 2 * P.mass X ∧ P.mass X ≤ 2 * (Q i).mass X) :
    O.future.MatchesNow Q := by
  exact m.of_moves
    (Eventually.of_forall fun i => Price.moves_delay (TriCat.exact_id _) (disp i).sends
      (fun X => (mass i X).1))
    (Eventually.of_forall fun i => Price.moves_delay (TriCat.exact_id _) (disp i).symm.sends
      (fun X => (mass i X).2))

variable {d k r u}

lemma of_cert (s : Iceblink d k r u) : Surface d k r u where
  cert := ⟨s⟩
  limit hz := fun Q disp mass =>
    let m := moves _ (s.displays _ hz).fits Q disp mass
    ⟨m, limit_iff d Q m⟩
  power := by
    intro z hz ι _ dims p band b P fits χ ψ heat beck
    -- By the power theorem, using this very acceleration.
    obtain ⟨t, up⟩ := s.box (band := band) (b := b)
    refine PowerAPI.powered (s.wired up hz fits) (fun i => (heat i).spark) ?_
    intro X Y iso
    exact beck X Y ⟨((s.same.some.app X).symm.trans iso.some)⟩

end

theorem extruder [IceblinkLaw] [CoreLaw] [Rekindle] [SealLaw] [DayLaw] : Blizzard where
  surface bright ring fit x _ k r _ u :=
    of_cert (IceblinkLaw.form bright ring fit x k r u).some
  returns b hc x _ k r _ u := by
    obtain ⟨_, _, ring⟩ := b.ring
    obtain ⟨cert⟩ := IceblinkLaw.form b.bright ring b.fits x k r u
    refine ⟨of_cert cert, fun z hz L hpos cost ↦ ?_⟩
    obtain ⟨_, age⟩ := ring.once.grown b.fits
    have movie := (CoreLaw.day b.bright.inert age .full).movie x
    have complete := (age.lights .full).ready.seated .full hz
    have := b.lengths
    exact Rekindle.duo k.toCamera movie.lively b.greeting hc hz
      ⟨complete.direct trivial, complete.inverse trivial⟩ (cert.base hz)
      (b.admits x k hz) hpos cost.hi b.beckons

end OAI.NumberTheory.Langlands.LatticeModifications.Iceland
