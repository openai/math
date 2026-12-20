module

public import OAI.NumberTheory.ShaFiniteness.Initial.Area.Translate

/-!
# Frugality at HN delays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Area

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D} [TapeTheory]

namespace Trial
open Stage.Obj

variable (T : Trial S) {t u v : ℝ}

abbrev leader (t) := S.tape.hn T.B t

/-- Generators at time t already fit in sec of that time's HN cut.
Here we use saturation against general modules, not just neutral ones. -/
lemma contain (ht : 0 ≤ t) (v : ℝ) :
    S.gen T.zeroes (t+T.mu) v ≤
      S.tape.sec T.B (T.leader t) v ⊓ (S.ev T.test v).ker := by
  have h := T.zeroes_module.gen_le (t+T.mu) v
  have k := S.tape.le_sat_of_small (S.module_gen _ _) (S.tape.small_hn T.B t)
    (T.span_zeroes_le ht)
  exact le_inf (le_inf (h.trans (T.zeroes_le_sol v)) (k v))
    (h.trans (T.zeroes_le_ker v))

/-- Test evaluation on sec of HN, with sections wide enough that
the generated test kernel at a slightly later time applies to the
slightly larger cut. -/
lemma sec_bound (ht : 0 ≤ t) (hu : t < u) (hv : u+T.mu ≤ v) :
    len ((S.ev T.test v).map (S.tape.sec T.B (T.leader t) v)) ≤
      (v-u)*len (T.leader u) - (v-(u+T.mu))*len (T.leader t) := by
  have le : T.leader t ≤ T.leader u := S.tape.hn_mono T.B hu.le
  apply le_trans (len_mono ((S.ev T.test v).map_mono (S.tape.sec_mono T.B le v)))
  have uv : u ≤ v := (le_add_of_nonneg_right T.test.val.width_pos.le).trans hv
  have opt := S.tape.opt_hn T.B u
  have k := len_mono (T.contain (ht.trans hu.le) v)
  rw [S.tape.len_gen T.zeroes_module T.zeroes_prefix hv,T.translate] at k
  rw [Hom.len_map,gap,opt.len_sec uv]
  unfold leader solutions at *
  linarith only [k,opt.eq,mul_le_mul_of_nonneg_left (T.le_len_span_zeroes hu) (sub_nonneg.mpr hv)]

lemma sec_final (ht : 0 ≤ t) (hv : t+T.mu < v) :
    len ((S.ev T.test v).map (S.tape.sec T.B (T.leader t) v)) ≤ T.mu*len (T.leader t) := by
  have i : Tendsto id (𝓝[>] t) (𝓝 t) := tendsto_id'.mpr nhdsWithin_le_nhds
  rw [show T.mu*len (T.leader t) =
    (v-t)*len (T.leader t) - (v-(t+T.mu))*len (T.leader t) by ring]
  refine ge_of_tendsto (((i.const_sub v).mul (S.tape.hn_right T.B t).len).sub
    (((i.add_const T.mu).const_sub v).mul_const (len (T.leader t)))) ?_
  filter_upwards [self_mem_nhdsWithin,(i.add_const T.mu).eventually (ge_mem_nhds hv)]
    with u hu hv' using T.sec_bound ht hu hv'

end Trial
end OAI.NumberTheory.ShaFiniteness.Area
