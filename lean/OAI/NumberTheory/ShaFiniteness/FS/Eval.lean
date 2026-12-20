module

public import OAI.NumberTheory.ShaFiniteness.Tape.Upper

public import OAI.NumberTheory.ShaFiniteness.FS.Fine
public import OAI.NumberTheory.ShaFiniteness.FS.Heavy

/-!
# Coverage, kernels and images of evaluation

Take increasingly heavy moves along a fixed cut and apply tie on
these histories to see that the evaluations, even of all sections
of that cut, lie in its view.

For optimizer cuts we can also control kernels of evaluation,
hence attain the entire view starting at a certain width.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace FS

variable {S : FS D} {B : S.tape.Hist} {X : S.tape.Cut} {a w : ℝ}

open Topology

/-- Approximation by optimizers after appending heavy moves. -/
theorem heavy (H : S.Valid B) (hx : S.Fine X) :
    ∃ (m : ℕ → Move D.K S.tape.Cut) (a : ℕ → ℝ) (Y : ℕ → S.tape.Cut) (d : ℕ → ℝ),
      Tendsto Y atTop (𝓝 X) ∧ Tendsto a atTop atTop ∧ Tendsto d atTop (𝓝 (S.tape.deg B X)) ∧
      ∀ i, (m i).X = X ∧ S.Valid (m i :: B) ∧ S.Fine (Y i) ∧
        Y i = S.tape.hn (m i :: B) (a i) ∧ d i ≤ S.tape.deg (m i :: B) (Y i) := by
  let a := fun i : ℕ => (i : ℝ) + 1
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  choose m e k c using fun i =>
    D.exists_active X (c := a i + a i * a i) (by unfold a; positivity)
  let Y := fun i => S.tape.hn (m i :: B) (a i)

  have h (i) := Tape.heavy (show S.tape.Small (m i).X from (e i).symm ▸ hx.small)
    (S.tape.opt_hn (m i :: B) (a i)) (by simp [a]) (c i).ge
  simp only [e] at h
  have hd : Tendsto (fun i => -S.tape.deg B X / a i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ha
  refine ⟨m,a,Y,(fun i => S.tape.deg B X - (-S.tape.deg B X / a i)),?_,ha,?_,?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => (h i).1) ?_
    simpa using hd.const_mul 2
  · simpa using hd.const_sub (S.tape.deg B X)
  · intro i
    have j := H.cons (m:=m i) (k i) ((e i).symm ▸ hx)
    exact ⟨e i,j,j.fine_hn _,rfl,(h i).2⟩

theorem Fine.ev_sat (hx : S.Fine X) (s w) :
    (S.ev s w).map (S.tape.sat X w) ≤ S.view s X := by
  obtain ⟨m,a,Y,_,hY,ha,_,h⟩ := S.heavy S.valid_nil hx
  refine ge_of_tendsto ((S.tie.continuousOn s _ hx.good).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hY,Eventually.of_forall fun i => (h i).2.2.1.good⟩)) ?_
  filter_upwards [ha.eventually (eventually_ge_atTop w)] with i hi
  obtain ⟨e,H,_,k,-⟩ := h i
  change _ ≤ S.view s (Y i)
  rw [k,← e,← S.tape.sec_nil]
  exact ((S.ev s w).map_mono (S.tape.sol_cons H.small.head [] w)).trans
    ((S.tie.ev_le H.active H.good s w).trans
      ((S.tie.view_le_view s (H.fine_hn w).good (H.fine_hn (a i)).good).mpr
        (S.tape.hn_mono _ hi)))

theorem Fine.ev_sec (hx : S.Fine X) (B s w) :
    (S.ev s w).map (S.tape.sec B X w) ≤ S.view s X :=
  ((S.ev s w).map_mono (S.tape.sec_le_sat B X w)).trans (hx.ev_sat s w)


theorem Valid.sec_kernel (H : S.Valid B) (hx : S.Fine X) (s w) :
    len (S.tape.sec B X w ⊓ (S.ev s w).ker) = len (S.tape.sec B X (w - s.val.width)) := by
  obtain ⟨m,a,Y,_,hY,ha,_,h⟩ := S.heavy H hx
  have k (w) : Tendsto (fun i => S.tape.sol (m i :: B) w) atTop (𝓝 (S.tape.sec B X w)) := by
    have k := S.tape.tendsto_sec_gap B w hY
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ k)
    filter_upwards [ha.eventually (eventually_ge_atTop w)] with i hi
    obtain ⟨e,H,_,he,-⟩ := h i
    have lo : S.tape.sec B X w ≤ S.tape.sol (m i :: B) w :=
      e ▸ S.tape.sol_cons H.small.head B w
    have up : S.tape.sol (m i :: B) w ≤ S.tape.sec B (Y i) w := by
      rw [he]
      exact le_inf (S.tape.sol_anti _ B w) ((S.tape.opt_hn ..).sol_le_sat hi)
    rw [dist_eq_d1,d1_eq,gap_eq_zero.mpr lo,add_zero]
    exact gap_mono_left up _
  exact tendsto_nhds_unique_of_eventuallyEq ((k w).inf_nhds tendsto_const_nhds).len (k _).len
    (Eventually.of_forall fun i => S.tie.ev_kernel (h i).2.1.active (h i).2.1.good s w)

theorem Valid.len_ev_sec (H : S.Valid B) (hx : S.Fine X) (s w) :
    len ((S.ev s w).map (S.tape.sec B X w)) =
      len (S.tape.sec B X w) - len (S.tape.sec B X (w - s.val.width)) := by
  rw [← H.sec_kernel hx,eq_sub_iff_add_eq]
  exact (S.ev s w).rank _

theorem Valid.ev_sec_opt (H : S.Valid B) (hx : S.Fine X)
    (h : S.tape.Opt B a X) (s : S.menu) (hw : a + s.val.width ≤ w) :
    (S.ev s w).map (S.tape.sec B X w) = S.view s X := by
  refine eq_of_len_eq (hx.ev_sec B s w) ?_
  rw [H.len_ev_sec hx,h.len_sec (by linarith [s.val.width_pos] : a ≤ w),
    h.len_sec (le_sub_iff_add_le.mpr hw),S.tie.len_view s hx.good]
  ring


theorem Valid.tendsto_ev_sec (H : S.Valid B) (hx : S.Fine X) (s) :
    Tendsto (fun w => (S.ev s w).map (S.tape.sec B X w)) atTop (𝓝 (S.view s X)) := by
  have k := S.tape.sec_growth B hx.small
  have l := (k.comp (tendsto_atTop_add_const_right _ (-s.val.width) tendsto_id)).sub k
  rw [sub_self] at l
  refine tendsto_iff_dist_tendsto_zero.mpr (l.congr (fun w => ?_))
  rw [dist_rank_of_le (hx.ev_sec B s w),H.len_ev_sec hx,S.tie.len_view s hx.good]
  simp only [Function.comp_apply,id_eq,← sub_eq_add_neg]; ring

theorem Valid.iSup_ev_sec (H : S.Valid B) (hx : S.Fine X) (s) :
    (⨆ w, (S.ev s w).map (S.tape.sec B X w)) = S.view s X :=
  le_antisymm (iSup_le (hx.ev_sec B s)) (le_of_tendsto' (H.tendsto_ev_sec hx s) (le_iSup _))

theorem Fine.iSup_ev_sat (hx : S.Fine X) (s) :
    (⨆ w, (S.ev s w).map (S.tape.sat X w)) = S.view s X := by
  simpa using S.valid_nil.iSup_ev_sec hx s

theorem Fine.res_view (hx : S.Fine X) {s t : S.menu} (h : t.val.Thin s.val) :
    (S.res s t).map (S.view s X) = S.view t X := by
  rw [← hx.iSup_ev_sat, ← hx.iSup_ev_sat, Stage.Obj.Hom.map_iSup]
  simp only [← Stage.Obj.Hom.comp_map, S.res_ev h]


theorem Good.res_view (hx : S.Good X) {s t : S.menu} (h : t.val.Thin s.val) :
    (S.res s t).map (S.view s X) = S.view t X := by
  obtain ⟨F,hF,kF⟩ := mem_closure_iff_seq_limit.mp hx.dense
  have k s := (S.tie.continuousOn s _ hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨kF,Eventually.of_forall fun i => (hF i).good⟩)
  exact tendsto_nhds_unique_of_eventuallyEq (((S.res s t).continuous_map.tendsto _).comp (k s))
    (k t) (Eventually.of_forall fun i => (hF i).res_view h)

end FS
end OAI.NumberTheory.ShaFiniteness
