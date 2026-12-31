module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Assay
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsDraft
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Brooch

/-! # Horizontal assay from continuous quotation -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG Lab Filter Supply PIT Emission XP
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

namespace Ore
variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  (hb : t.Backed U F a m b s)

variable {p : Batch (x.machine m).N} {w : Qty}
  (h : Swarm (m.station U F) w p)

include hb h

omit [Serre.Available] in
lemma ok : Ok U m p := by
  have k := hb.choose_spec
  obtain ⟨c,t⟩ := h.rankBound k.aboard.toFoundation
  refine ⟨c, ?_⟩
  filter_upwards [t] with i hi
  change len _ ((x.lamp m i).eye.eval _) ≤ c
  rw [Bench.Eye.len_eval, (k.age.lamp i).scale, one_mul]
  exact hi

variable [OpenWater]

omit [Serre.Available] in
lemma forms : Receipts.Valid U (Office.forms (x.machine m) p) :=
  h.forms hb.choose_spec.aboard.sail.anchor.wealth

variable {r : Receipts (x.machine m) p} {y : ℚ}

lemma grade [HarborCore]
    {value} (rate : (t.duo F a m).Quote (m.station U F) w y value)
    (v : r.Valid U)
    {c} (g : AtOre (m.station U F) p c) :
    (len _).sb (cut t U F a m y (ok hb h) r) = c * value := by
  have k := hb.choose_spec
  have e := HarborCore.reckon k.aboard.sail.anchor h v
  obtain ⟨g,V,mass⟩ := g
  have q := e.rate rate V mass
  rw [k.lit.pledge.flat.low, push_bot k.age.lamp, mul_comm] at q
  exact tendsto_nhds_unique (brooch (ok hb h) k.age.lamp e _) q

lemma sends (live : Live F a w y) {w' q} (h' : Swarm (m.station U F) w' q)
    (le : w ≤ w') {r'} (v : r.Valid U) (v' : Receipts.Valid U r') (f) :
    (rail (ok hb h) (ok hb h') f).push (cut t U F a m y (ok hb h) r) ≤
      cut t U F a m y (ok hb h') r' := by
  have k := hb.choose_spec
  have z := k.aboard.sail.tight
    ((k.lit.stretch _ _ live _ h'.white le).2 false)
  unfold cut rail
  rw [← ULPlan.sub_push]
  exact step_subtle _ (ok hb h') k.age.lamp (z h h' f r r' v v')

omit h in
def assay [HarborCore] (price : Qty → ℝ) (cont : Continuous price)
    (rate : ∀ w, Live F a w y →
      (t.duo F a m).Quote (m.station U F) w y (price w)) :
    Assay t U F a m y where
  price := price
  continuous := cont
  ok h := ok hb h
  forms h := forms hb h
  grade live h g v := grade hb h (rate _ live) v g
  sends live h h' le v := sends hb h live h' le v

end Ore
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
