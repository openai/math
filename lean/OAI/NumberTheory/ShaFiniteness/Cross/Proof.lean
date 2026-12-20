module

public import OAI.NumberTheory.ShaFiniteness.Cross.Theory
import OAI.NumberTheory.ShaFiniteness.Cross.Estimates
import OAI.NumberTheory.ShaFiniteness.Cross.Accounting
import OAI.NumberTheory.ShaFiniteness.Cross.Transport
import OAI.NumberTheory.ShaFiniteness.FS.MaskCal
import OAI.NumberTheory.ShaFiniteness.FS.Mask
import OAI.NumberTheory.ShaFiniteness.FS.Bite

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

variable [TapeTheory] [FlagTheory.{1}] [BasicPriceTheory]
variable {D : Script} {S : FS D} {p : Nat.Primes}

private theorem facts (R : S.Dose p) (s : S.menu) : R.Facts s where
  ev_le h w := h.ev_sat ..
  reaches h := (R.valid.ev_sec_opt (R.valid.fine_hn _) (S.tape.opt_hn _ _) s h).ge
  eval w := R.valid.ready.integral_sol s w
  gate w _ h := R.valid.current.integral_vert s (Op.good_gate _) h.gate_on_hist (D.wc_gate _ le_rfl)
  unit {q} hne d w w' v :=
    let A := R.valid.current.plate s
    ⟨_, A.sync (D.rat_lift (D.rat_pow q d)) w w' ⟨p,v⟩, A.pow_other ⟨p,v⟩ hne d⟩
  top w := by rw [← R.deg_top]; exact R.valid.current.mass_charged s w

namespace Cross.Run

private theorem ready {R : S.Dose p} {s q d} (r : Run R s q d) {M} (h : S.Mask s M) :
    r.Ready M := by
  have hm j : S.Mask s (r.slide M j) := by
    rw [r.slide_eq]
    exact h.sup (.view (r.fine_refCut j))
  exact ⟨fun j => (hm j).cal, fun j => (hm j).good⟩

end Cross.Run

public theorem crossTheory : CrossTheory where
  report R s _ hne _ _ hd hP := by
    obtain ⟨m,hm⟩ := Cross.Mesh.exists_long hd (R.hist.cost + s.val.width)
    let r : Cross.Run R s _ _ := ⟨m,hne,hm,facts R s⟩
    exact ⟨{
      flag := r.flag
      penalty M u := r.path.charge M (r.slide M) ⟨_,u⟩ hP.le
      simple _ := r.simple _
      good h := r.good _ (r.ready h).ok
      near _ := r.near _
      mean h := r.mean _ (r.ready h).ok
      signal h := r.signal _ (r.ready h).ok
      nonneg _ _ := r.path.charge_nonneg ..
      budget h := r.budget (r.ready h) hP.le
      comparison h h' _ hk u := r.comparison (r.ready h) (r.ready h') hk u hP.le
    }⟩

end OAI.NumberTheory.ShaFiniteness
