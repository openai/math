module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Monocle
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Mono
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Ore.Streak
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Brooch

/-! # Monocle through narrow clear glass -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG Lab Filter Supply PIT Emission XP
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  (hb : t.Backed U F a m b s)

variable [Service] [OpenWater] [HarborCore]

include hb in
private lemma grantEye : Nonempty (Monocle t U F a m) := by
  have k := hb.choose_spec
  have w := hb.life.sent.laws
  have g : (t.office F a m).ClearGlass :=
    ⟨fun i => (k.age.lamp i).dark, fun i => (k.age.lamp i).factor⟩
  let v := w.monoView g
    (fun {p} h => by
      change ((t.duo F a m).lo p.tag.yaw).airClaim (m.station U F) (Office.forms _ _) = ⊥
      rw [k.lit.pledge.flat.low, push_bot k.age.lamp]
      have e := HarborCore.reckon k.aboard.sail.anchor h.swarm (Ore.forms hb h.swarm)
      exact le_bot_iff.mp (((subtle_iff_air ..).mp e.bot.1).trans ((air _ _).fuse.cut_bot _).le))
    (fun h => (g.path.finite_obj_iff ..).mpr (Ore.ok hb h.swarm))
  refine ⟨⟨v,fun {p} h eq => (v.monic h).isIso (Mor.epic_iff_range.mpr ?_)⟩⟩
  rw [v.room]
  change crumb (v.ok h) ((t.duo F a m).hi p.tag.yaw) (Office.forms _ _) = ⊤
  rw [eq, k.lit.pledge.flat.zero]

  have e := HarborCore.reckon k.aboard.sail.anchor h.swarm (Ore.forms hb h.swarm)
  exact (crumb_rates (v.ok h) k.age.lamp e).top

omit [Serre.Available] in
public theorem monocleProof : MonocleAPI where
  get := fun hb => grantEye hb

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
