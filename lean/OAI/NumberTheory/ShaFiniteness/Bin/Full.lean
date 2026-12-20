module
public import OAI.NumberTheory.ShaFiniteness.Bin.Slot

/-!
# Full slot laws on a bin
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FS.Bin.Respects
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

variable {D : Script} [TapeTheory] {S : FS D} {b : S.Bin} {e : Gate →* Gate}
  (h : b.Respects e) (s : S.menu)

private theorem rank_slot {T : D.R} (hp : T.Pure) (hr : T.Rat D.n) :
    len ((h.slot s).vert T).range = (h.slot s).obj.vol * T.rank := by
  have kl : SpecAction.Stable D.n (S.slot s).vert (b.vLo s) := by
    intro A r p; rw [← Op.rename_pure e p]; exact h.stable_vLo_vert s r
  have kh : SpecAction.Stable D.n (S.slot s).vert (b.vHi s) := by
    intro A r p; rw [← Op.rename_pure e p]; exact h.stable_vHi_vert s r
  have m := b.len_pre s ⊤
  rw [pre,Cut.pre_top] at m
  have vol : len (b.vHi s) = (h.slot s).obj.vol + len (b.vLo s) := m
  rw [h.slot_vert_intervalMap s hr]
  erw [Hom.len_interval_range]
  rw [Op.rename_pure e hp,gap,((S.full s).specRank.len_map kh hr hp).1,
    (S.full s).specRank.map_eq_inf kh hr hp, inf_comm _ (b.vLo s),← inf_assoc,
    inf_eq_left.mpr (b.vLe s),((S.full s).specRank.len_map kl hr hp).2,vol]
  ring

variable (b) in
omit h in
theorem _root_.OAI.NumberTheory.ShaFiniteness.FS.Bin.stable_vLo_pr (A) : ((S.slot s).pr A).Stable (b.vLo s) :=
  (S.tie.split s b.fine_lo.good).pr A

variable (b) in
omit h in
theorem _root_.OAI.NumberTheory.ShaFiniteness.FS.Bin.stable_vHi_pr (A) : ((S.slot s).pr A).Stable (b.vHi s) :=
  (S.tie.split s b.fine_hi.good).pr A

theorem slot_pr_intervalMap (A) :
    (h.slot s).pr A = ((S.slot s).pr A).intervalMap _ _ _ _
      (b.stable_vLo_pr s A) (b.stable_vHi_pr s A) := by
  rw [h.slot_pr]
  exact Hom.patch_eq _ _

private theorem sep_pr (σ w) :
    ((h.slot s).sep w).Integral ((h.slot s).sep w) ((h.slot s).pr {σ}) := by
  have xl := (S.good_apart b.H s (b.a+w)).mpr (b.fine_lo.good_view s)
  have xh := (S.good_apart b.H s (b.a+w)).mpr (b.fine_hi.good_view s)
  rw [h.slot_pr_intervalMap]
  exact (b.valid.current.integral_pr s σ (b.a+w)).intervalMap
    _ _ (b.vLe s) xl xh _ _ (b.vLe s) xl xh _ _

theorem full : (h.slot s).Full where
  rank_vert := h.rank_slot s
  integral k _ _ hw := h.integral_vert s k hw
  integral_pr := h.sep_pr s
  enf_maps k u i := h.sends_patch s k u
    (b.valid.current.sends_enfs s (k.rename h.inj) (h.honors_rename k u) (i.rename h.inj))
  base_maps k u i bc := h.sends_patch s k u
    (b.valid.current.sends_bases s (k.rename h.inj) (h.honors_rename k u) (i.rename h.inj) bc.rename)

end OAI.NumberTheory.ShaFiniteness.FS.Bin.Respects
