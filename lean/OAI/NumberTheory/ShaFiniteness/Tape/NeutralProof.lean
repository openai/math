module

public import OAI.NumberTheory.ShaFiniteness.Tape.Perturb
public import OAI.NumberTheory.ShaFiniteness.Tape.Bridge

/-!
# Neutral solutions

We didn't have to prove the windows of each lattice neutral. Instead, use
generation up to vanishing error by the clearing scalar (the `bridge` argument).
This proves neutrality at one move, in the case of a finite-height cut. Extend by
continuity to admissible cuts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open Filter Topology OAI.NumberTheory.HeckeWeil.AR Stage Stage.Obj Tower

variable {D : Script} {S : Square D} (t : Tape S)

open scoped Proof

variable [t.HasCharts] [t.Register] [t.Low]

theorem neutral_cons_small {B} (ih : S.Neutral (t.sol B)) {m : Move D.K t.Cut}
    (hm : t.Small m.X) :
    S.Neutral (t.sol (m :: B)) := by
  obtain ⟨f,hf⟩ := D.exists_clears m.v m.nonneg
  have hle : t.bridge B m f ≤ t.sol (m :: B) :=
    fun w => sup_le (t.sol_cons' hm B w)
      (t.sol_shift' m B hf.good hf.scalar hf.divAt (t.wc_bridge hf w))
  have k := t.dist_bridge_of (t.module_sol' B) hf hle _ _ (t.sol_growth' B)
    (t.sec_growth' B hm) ((t.deg_cons_top' hm.adm B) ▸ t.sol_growth' (m :: B))
  intro w
  apply (S.neutral w).isClosed_neutral.mem_of_tendsto
    ((t.prefixClosed_sol' (m :: B)).tendsto_comap k w)
  filter_upwards [eventually_ge_atTop w] with u hu
  exact (S.neutral w).comap (S.neutral u) (S.send_integral Op.good_one (D.wc_one hu))
    ((S.neutral u).sup ((S.neutral u).inf (ih u) (t.neutral_sat m.X u))
      ((S.neutral _).map (S.neutral u) (S.send_integral hf.good (t.wc_bridge hf u)) (ih _)))

theorem neutral_sol' (B) : S.Neutral (t.sol B) := by
  induction B with
  | nil => rw [sol_nil']; exact fun w => (S.neutral w).top
  | cons m B ih =>
    by_cases h : t.Adm m.X
    · obtain ⟨x,hx,lx,-⟩ := t.read_seq h
      intro w
      have l : Tendsto (fun n => t.sol ({m with X := x n} :: B) w)
          atTop (𝓝 (t.sol (m :: B) w)) := by
        refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
          (fun n => ((t.near_self B).cons m (hx n).adm h).sol w) ?_)
        simpa using ((lx.dist (tendsto_const_nhds (x := m.X))).const_mul m.cost).add_const 0
      exact (S.neutral w).isClosed_neutral.mem_of_tendsto l
        (Eventually.of_forall fun n => t.neutral_cons_small ih (hx n) w)
    · let b := t.cheap_bot'.small
      have e (v) : t.red v m.X = t.red v ⊥ := by
        rw [red,ite_eq_right h]
        exact Sub.eq_of_rank bot_le (by rw [rank_red v b.adm,Sub.rank_bot,Obj.Cut.len_bot])
      have k (v) : t.lat (m :: B) v = t.lat ({m with X := ⊥} :: B) v := by
        classical
        simp only [lat_cons,e]
      rw [le_antisymm (t.sol_le_of_lat_le fun v => (k v).le)
        (t.sol_le_of_lat_le fun v => (k v).ge)]
      exact t.neutral_cons_small ih b

namespace Proof

scoped instance solutions : t.Solutions where
  sol_nil := t.sol_nil'
  deg_sol B w := t.neutral_sol' B w
  module_sol := t.module_sol'
  prefixClosed_sol := t.prefixClosed_sol'
  sol_act := t.sol_act'
  sol_gate := t.sol_gate'
  comap_sol_block := t.comap_sol_block'
  sol_anti := t.sol_anti'
  sol_cons := t.sol_cons'
  sol_shift := t.sol_shift'

end Proof
end OAI.NumberTheory.ShaFiniteness.Tape
