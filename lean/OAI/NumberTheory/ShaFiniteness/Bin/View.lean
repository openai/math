module
public import OAI.NumberTheory.ShaFiniteness.Bin.Full
public import OAI.NumberTheory.ShaFiniteness.Rebuild.Interval

/-!
# Slot views
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FS.Bin
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

variable {D : Script} [TapeTheory] {S : FS D} {b : S.Bin} {e : Gate →* Gate}
  (h : b.Respects e) (s : S.menu)
variable {X Y : S.tape.Cut}

theorem Good.view_inf (hx : b.Good X) (hy : b.Good Y) :
    b.view s (X ⊓ Y) = b.view s X ⊓ b.view s Y := by
  apply Cut.pre_injective
  rw [Cut.pre_inf]
  change b.pre s _ = b.pre s _ ⊓ b.pre s _
  rw [(hx.inf hy).pre_view,hx.pre_view,hy.pre_view,S.tie.view_inf s hx.cut hy.cut]

theorem Good.view_sup (hx : b.Good X) (hy : b.Good Y) :
    b.view s (X ⊔ Y) = b.view s X ⊔ b.view s Y := by
  apply Cut.pre_injective
  rw [Cut.pre_sup]
  change b.pre s _ = b.pre s _ ⊔ b.pre s _
  rw [(hx.sup hy).pre_view,hx.pre_view,hy.pre_view,S.tie.view_sup s hx.cut hy.cut]

theorem Good.view_le (hx : b.Good X) (hy : b.Good Y) :
    b.view s X ≤ b.view s Y ↔ X ≤ Y := by
  rw [← Cut.pre_le_pre]
  change b.pre s _ ≤ b.pre s _ ↔ _
  rw [hx.pre_view,hy.pre_view,S.tie.view_le_view s hx.cut hy.cut]

theorem Good.gap_view (hx : b.Good X) (hy : b.Good Y) :
    gap (b.view s X) (b.view s Y) = s.val.width * gap X Y := by
  rw [← Cut.gap_pre]
  change gap (b.pre s _) (b.pre s _) = _
  rw [hx.pre_view,hy.pre_view,S.tie.gap_view s hx.cut hy.cut]

theorem Good.vLo_le_view (hx : b.Good X) : b.vLo s ≤ S.view s X :=
  (S.tie.view_le_view s b.fine_lo.good hx.cut).mpr hx.lo

theorem Good.view_le_vHi (hx : b.Good X) : S.view s X ≤ b.vHi s :=
  (S.tie.view_le_view s hx.cut b.fine_hi.good).mpr hx.hi

namespace Respects

theorem view_grade (hx : b.Good X) (hy : b.Good Y) {T : D.R} (k : T.Rat D.n) :
    b.view s (X ⊓ (S.tape.act (Op.rename e T)).comap Y) =
      b.view s X ⊓ ((h.slot s).vert T).comap (b.view s Y) ∧
    b.view s ((S.tape.act (Op.rename e T)).map X ⊔ Y) =
      ((h.slot s).vert T).map (b.view s X) ⊔ b.view s Y := by
  have r := k.rename h.inj
  have g := Hom.pre_grade _ _ _ _ _ (h.stable_vLo_vert s k) (h.stable_vHi_vert s k)
    (b.view s X) (b.view s Y)
  dsimp only at g
  have vx := hx.pre_view s
  have vy := hy.pre_view s
  unfold pre at vx vy
  rw [vx,vy] at g
  rw [h.slot_vert_intervalMap s k]
  constructor
  · rw [view, S.tie.view_inf s hx.cut (hy.cut.comap r), S.tie.view_comap s hy.cut r, ← g.1]
    exact Cut.part_pre ..
  · rw [view, S.tie.view_sup s (hx.cut.map r) hy.cut, S.tie.view_map s hx.cut r, ← g.2]
    exact Cut.part_pre ..

theorem good_view (hx : b.Fine X) : (h.slot s).Good (b.view s X) := by
  rw [h.slot_good,hx.good.pre_view]
  exact hx.cut.good_view s

theorem cal_view (hx : b.Good X) : (h.slot s).Cal (b.view s X) := by
  apply h.slot_cal
  rw [hx.pre_view]
  exact S.tie.cal_view s hx.cut

theorem pre_branch (σ) (U : (b.spanObj s).Cut) :
    b.pre s ((h.slot s).branch σ U) = b.vLo s ⊔ (S.slot s).branch σ (b.pre s U) := by
  rw [pre,BAction.branch,h.slot_pr_intervalMap]
  erw [Hom.pre_map,inf_eq_right.mpr (b.vLe s)]
  rfl

theorem split_view (hx : b.Good X) : (h.slot s).Split (b.view s X) := by
  intro σ
  apply (Cut.pre_le_pre (b.vLo s) (b.vHi s) _ _).mp
  change b.pre s _ ≤ b.pre s _
  rw [h.pre_branch,hx.pre_view]
  exact sup_le (hx.vLo_le_view s) (S.tie.split s hx.cut σ)

theorem cal_branch (σ) (hx : b.Good X) :
    (h.slot s).Cal ((h.slot s).branch σ (b.view s X)) := by
  apply h.slot_cal
  rw [h.pre_branch,hx.pre_view]
  apply (S.full s).cal_split ((S.tie.split s b.fine_lo.good).sup ((S.slot s).split_branch σ _))
  intro τ
  rw [(S.slot s).branch_sup]
  by_cases he : τ = σ
  · rw [he,BAction.branch_branch_self,
      sup_eq_right.mpr ((S.slot s).branch_mono σ (hx.vLo_le_view s))]
    exact S.tie.cal_branch s σ hx.cut
  · rw [(S.slot s).branch_branch_ne he,sup_bot_eq]
    exact S.tie.cal_branch s τ b.fine_lo.good

theorem len_branch (σ) (hx : b.Good X) :
    len ((h.slot s).branch σ (b.view s X)) = s.val.width / D.g * b.wt X := by
  rw [BAction.branch,h.slot_pr_intervalMap]
  erw [Hom.len_interval_map]
  change gap ((S.slot s).branch σ (b.pre s _)) _ = _
  rw [hx.pre_view,gap,S.tie.len_branch s σ hx.cut,
    ← (S.tie.split s hx.cut).inf_range,inf_right_comm,
    inf_eq_right.mpr (hx.vLo_le_view s),vLo,
    (S.tie.split s b.fine_lo.good).inf_range,S.tie.len_branch s σ b.fine_lo.good,
    wt,mul_sub]

end Respects
end OAI.NumberTheory.ShaFiniteness.FS.Bin
