module

public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsDraft
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Sliver
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Spectrum.API
import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Audit
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Mates

@[expose] public noncomputable section

/-! # Annual verification material -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open _root_.Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

open Emission Oriel

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}

  {b : x.Buttons} {s : ℕ → ℕ} {d : Deck U}
  (age : x.Age U b s d F m)

include age

omit [Serre.Available] in
private lemma ok {q : Batch (x.machine m).N} {w}
    (h : Swarm (m.station U F) w q) : Ok U m q := by
  obtain ⟨c,t⟩ := h.rankBound age.aboard.toFoundation
  refine ⟨c, ?_⟩
  filter_upwards [t] with i hi
  change len _ ((x.lamp m i).eye.eval _) ≤ c
  rw [Bench.Eye.len_eval, (age.lamp i).scale, one_mul]
  exact hi

theorem annex [OpenWater] : Annex x U F m where
  ok := ok age
  forms h := h.forms age.aboard.sail.anchor.wealth
  file h v := (acquit age.aboard.sail.anchor h v).file age.lamp (ok age h.swarm)

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

/-! # Record atlas -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open _root_.Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG Lab Probe Emission XP Oriel

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}

variable [OpenWater] [HarborCore] [DayLaw] [CastLaw] [CanvasLaw]
  {b : x.Buttons} {s : ℕ → ℕ} {d : Deck U}

omit [HarborCore] in
theorem register (age : x.Age U b s d F m) : Register x U F m where
  toAnnex := annex age
  full := age.lamp
  audit w p := audit w p age.prod.toSetup (le_refl 0)
  filament := Oriel.filament age
  assay := ⟨_, (bare x U F m).studio.heart.master.toGood⟩
  sight h c := age.prod.valid.sightline c h

omit [Serre.Available] in
theorem atlasProof [WhAPI] [Spectrum] [Service] [MonocleAPI]
    [HoodAPI] [OreLaw] : Atlas where
  bare := register
  paid hb := by
    have k := hb.choose_spec
    refine ⟨register k.age,WhAPI.exists_record hb,
      fun hf hg => (bureauRim hb).same (hf.carve hb) (hg.carve hb) (Twin.refl _),
      fun hw => Spectrum.sees hb hw,?_,ofSparse hb,OreLaw.grant hb⟩
    intro w y hy
    have ten := enter_upper (k.age.prod.toSetup.parcel w).approaches.supports
    filter_upwards [ten.eventually (upper_live k.age.nonempty k.lit.pos hy)] with z hz p e
    erw [peak,port,Playbill.plate_width]
    rw [← e] at hz
    rwa [← p.2.approaches.supports.extend_pack]

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear
